"""Compact physical multipliers after the terminal comparison, using the certified K76 polynomial."""
import os,sys
from pathlib import Path
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Ordinary-lower/late76'))
import wide73 as w
from wide73 import *

import hashlib
for file,h in [('wide73.py','3f1e2ff5c03f6e45ca4fb70c5c131e15db0a660608f81a37fe29dee79e31b98f'),('center32.py','57d94c5971bb52059f23eebe38a9e40a333b0fbca8e429446b2787a8e5b6a25d')]:
 assert hashlib.sha256(Path(w.__file__).with_name(file).read_bytes()).hexdigest()==h
calls=[]
def narrow_inputs(a,b,v0,v1,m0,m1,k):
 calls.append(a)
 if str(a)=='-.030':
  assert b=='.24'
  return Vals(a,b,808,850,40,48,8)
 assert str(a)=='-.354' and b=='.0313'
 return Vals(a,b,0,981,-94,8,9)
# Only the signed moment inputs differ. No file changes.
w.Vals=narrow_inputs
f,e=w.evalrect('8.054','8.094','8.990','9.061')
assert calls==['-.030','-.354']
assert 2440<f<4988 and 1886<e<3924
print('PASS compact pressure columns before remote and ray corrections')
