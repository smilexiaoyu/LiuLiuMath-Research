# Six integers of diameter 93: reproducibility
The paper and notation refer to one explicitly defined infinite word. The four
Lean sources below are byte-for-byte identical to the previously kernel-checked
sources. The numeric results and hashes from those builds are in
evidence/verification.json; local paths and machine identifiers are omitted.

Run the standalone Python checks (Python 3, no packages, do not use -O):
    python3 -B checks/certificate.py
    python3 -B checks/independent.py
These checks do not replace the all-length Lean proof.

Using an already installed, matching Lean 4.36.0 (revision in the JSON), start
from this directory. Use a fresh build directory and set LEAN_PATH to it:
    mkdir -p build
    export LEAN_PATH="$(pwd)/build"
    for m in Source97Core D93InnerCore D93Inner D93; do
      lean --trust=0 -j1 -M2304 -s32768 -DwarningAsError=true -DElab.async=false \
        -R src -o "$LEAN_PATH/$m.olean" "src/$m.lean" || exit 1
    done
No Mathlib or Lake environment is needed. The last file prints the axioms of
SixIntegers.D93.exact_alphabet and SixIntegers.D93.all_lengths. On a managed
research host, schedule the replay through its ordinary resource gate.

Source and checks: Apache-2.0. The manuscript is separately licensed CC BY 4.0.
