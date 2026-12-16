"""Run all independent checks, recording new results outside the certificate.
Usage: python3 -B run.py /path/to/Witsenhausen-Value-Certificate new-results
"""
import os, sys, subprocess, tempfile
from pathlib import Path
from decimal import Decimal as D, getcontext
import flint
assert __debug__
root=Path(__file__).resolve().parent
cert=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
assert (cert/'Proof.tex').is_file() and not out.is_relative_to(cert)
out.mkdir(parents=True,exist_ok=False)
py=[sys.executable,'-B']
print('Python',sys.version,'python-flint',flint.__version__,flush=True)
def test(file,name,*args):
    print(file,flush=True)
    with (out/(name+'.txt')).open('wb') as f:
        subprocess.run([*py,root/file,*args],stdout=f,stderr=subprocess.STDOUT,check=True)
def sweep(file,name,data,tmp):
    exe=tmp/name
    args=[os.getenv('CXX','clang++'),'-std=c++17','-O3','-fsanitize=undefined','-fno-sanitize-recover=all']
    if sys.platform=='darwin':
        sdk=os.getenv('SDKROOT') or subprocess.check_output(['xcrun','--show-sdk-path'],text=True).strip()
        args+=['-isysroot',sdk]
    print(file,flush=True)
    subprocess.run([*args,root/file,'-o',exe],check=True)
    with data.open('rb') as f,(out/(name+'.txt')).open('wb') as g:
        subprocess.run([exe],stdin=f,stdout=g,stderr=subprocess.STDOUT,check=True)
test('endpoints.py','endpoints')
for name in ('exterior','rank','phase13','feasible'):
    test('check_'+name+'.py',name,cert)
test('retained/bridge.py','bridge')
for name in ['walls','weighted','curvature','polynomials']:
    test('current/'+name+'.py',name)
with tempfile.TemporaryDirectory() as folder:
    tmp=Path(folder)
    # Generate retained table with the supplied code. Other checks recompute
    # prices and run the graph against this same integer table.
    data=tmp/'ordered.dat'
    with (out/'tables.txt').open('wb') as f:
        subprocess.run([*py,'-c',"import sys,runpy,pathlib;sys.path.insert(0,'checks');pathlib.Path(sys.argv[1]).write_bytes(runpy.run_path('checks/table.py')['raw'])",data],
                       cwd=cert/'retained',stdout=f,stderr=subprocess.STDOUT,check=True)
        tab=tmp/'current.dat'
        with tab.open('wb') as g:
            subprocess.run([*py,root/'current/path_data.py',cert/'current/checks/Path.py'],stdout=g,stderr=f,check=True)
    sweep('current/shortest.cpp','shortest',tab,tmp)
    sweep('retained/ordered.cpp','ordered',data,tmp)
    test('retained/ordered_sites.py','ordered_sites',data)
    test('retained/ordered_prices.py','ordered_prices',data)
getcontext().prec=65
U=D('.166922310095540647682618268095951')
L0=D('.16692231009554064768247581')
L1=D('.16692231009554064768247581466418')
L2=L1+D('1.42366402285e-22')
assert U-L0-D('1.42319569e-22')<D('2e-25')
assert L2>D('.166922310095540647682618181066') and U-L2<D('8.704e-26')
print('Conditional arithmetic using lower endpoints',L2,'gap below',U-L2)
print('Finished all independent checks. Analytic limitations are in the report.')
