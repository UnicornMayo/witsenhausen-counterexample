# Independent checks of the ordering calculation

The three programs use the 34,205 integer entries produced by the original table generator. They check the values and bounds independently. The fresh forward minimization keeps the two wings together at every step.

From an extracted copy of the certificate run the following inside `retained/`. Set `checks_dir` to the folder containing these audit scripts. The table and executable go into a separate scratch folder. Python 3.12 and python-flint 0.9.0 were used.

```sh
scratch=$(mktemp -d)
python3 -B -c "import sys,runpy;sys.path.insert(0,'checks');open(sys.argv[1],'wb').write(runpy.run_path('checks/table.py')['raw'])" "$scratch/ordered.dat"
python3 -B "$checks_dir/ordered_sites.py" "$scratch/ordered.dat"
python3 -B "$checks_dir/ordered_prices.py" "$scratch/ordered.dat"
clang++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all "$checks_dir/ordered.cpp" -o "$scratch/ordered"
"$scratch/ordered" <"$scratch/ordered.dat"
```

The audit host needed `-isysroot /Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk` for the compiler.

1. `ordered_sites.py` uses the Gaussian error function and first moment identity for the piecewise linear quadrature weights, then checks each tabulated vertex weight. The quartic in the loss adjustment has second derivative at most `-2(1.0195)+27.6/16<0`. Hence a rational tangent on the bisection interval bounds its maximum from above. The program checks every stored upper bound, the two curvature deductions per spacing and the dropped credits.
2. `ordered_prices.py` splits the observation interval at every eroded mask jump. On each open subinterval the two likelihood weights are constant multiples of two Gaussians. Direct Arb complex quadrature of their harmonic product is valid there, since a pole causes nonfinite ball division. This checks every one of the 7,957 nonzero credits independently of reciprocal-polynomial approximation and prior-ratio interpolation.
3. `ordered.cpp` traverses all 406,010,880 admissible edges over 961 locations and 32 labels. It checks both directed tests on each gap, with a separate least price of a path having a failure. It includes the two span tests and the empty path. Longer gaps are processed in the same forward traversal. This independently checks the reflection and gap-splitting optimization in the supplied code.
4. The minimum is 0.166454620607747342 over all paths and 0.166934107857570737 over paths with a failure, after the 0.0000268844168 allowance. Under the analytic interpolation bounds a draw that passes every test must have positive probability. It is a bound for the auxiliary graph and has no standalone interpretation as a lower bound on the unrestricted value.

These checks still require the analytic reduction to the path prices, including the local price inequalities, interpolation and mask erosion. They do not check H63 or L63 or later parts of the certificate. The two Python scripts use the same interval library as the original certificate.
