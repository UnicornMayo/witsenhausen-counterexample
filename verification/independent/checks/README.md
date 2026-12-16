# Independent checks of the Witsenhausen value certificate

Read the accompanying PDF first. The sharper lower endpoints depend on the inherited physical localization and receiver inequalities on pages 3–7. Each computation tests a specified part of the argument. No combination of exit statuses supplies those analytic hypotheses.

## Run the checks

Use a fresh extraction of the user's certificate, Python 3.12 with python-flint 0.9.0, and a C++17 compiler supporting 128-bit integers and undefined-behavior sanitization. The audit used Python 3.12.16 and Clang on macOS. Keep assertions enabled. From this folder, set the certificate path and choose a new results directory outside the certificate.

```sh
cert="/path/to/Witsenhausen-Value-Certificate"
python3 -B run.py "$cert" ../new-results
```

The audit host used the environment setting `SDKROOT=/Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk`. The launcher otherwise detects the default macOS SDK. The compiler defaults to `clang++`. Set `CXX` to a compiler executable if needed. The launcher compiles into temporary storage. It uses the certificate's table generator as a source of entries to test and runs its current graph input routine for an equality check. Use a trusted local extraction.

For the four main calculations without invoking any certificate programs, run the following from this folder. They read trial data or literal constants, with no package modules imported.

```sh
python3 -B check_feasible.py "$cert"
python3 -B check_rank.py "$cert"
python3 -B check_phase13.py "$cert"
python3 -B check_exterior.py "$cert"
```

| File | Scope |
|---|---|
| `check_feasible.py` | Full sender cost and conditional fifth and sixth measurements by a Fejér rule and half-step observation lattice |
| `check_rank.py` | Signed phase intervals for the three quadratic forms used in the value comparison |
| `check_phase13.py`, `phase13.md` | Independent moving thirteen-panel price with both residuals, truncation, quadrature and a uniform chord |
| `check_exterior.py` | Both measurement rows and all mean and departure cells using a separate near integral and positive far lattice |
| `retained/bridge.py` | The six switch corners, mass, odds, final tail and eleven-panel debit at the specified physical allowances |
| `retained/ordering.md`, `ordered*` in that folder | Independent input bounds for all 34,205 entries and a forward graph calculation replacing the reflection shortcut |
| `current/current-notes.md`, `current/*.py`, `current/shortest.cpp` | The distinct .166911408 route, including a second graph calculation and derivative, curvature and binary tests |
| `endpoints.py` | Exact decimal subtractions and rounding margins with no interval dependency |
| `Audit.tex` | Report source, compiled with Tectonic |

## Supplied replay

The certificate's own replay was a separate run in the fresh original extraction. It can be rerun from the root of either documented release with the commands below. The three supplementary scripts are optional.

```sh
cd "$cert"
python3 -B verify.py full
python3 -B audit/KappaAudit.py
python3 -B audit/NearAudit.py
python3 -B audit/Witness.py
```

The file `results/replay.txt` is the original full run, including timing. In this distribution the interpreter path is abbreviated to python3.12. The three capitalized filenames under `results/` are the supplementary replays. The other text files contain the audit programs' output. Nine supplied log blocks matched inside the full run. The other three matched their separate runs. Repeating the same program establishes reproducibility only. The numerical cross-checks use different calculations but share the same interval library in many places.

The input ZIP was replaced during this work. See `results/provenance.txt` for both manifest identities and a bytewise comparison. The second extraction changed only explanatory material and the manifest. I checked the new integrity run separately. No input from the optional historical ZIP was used. The report concerns the extracted files, independently of the authenticity of the stated Git commit.

The included `SHA256SUMS` lists the audit files other than itself. On macOS use `shasum -a 256 -c SHA256SUMS` from this folder.
