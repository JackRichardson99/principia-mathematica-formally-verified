# Reproducing the Programme II checks

```sh
export PATH=$HOME/.elan/bin:$PATH
git clone https://github.com/JackRichardson99/principia-mathematica-formally-verified pm && cd pm
git fetch origin <branch> && git checkout <commit>      # from the PR table
lake build Calculus
mkdir -p .lake/build/lib/lean/Research/M2
for m in Binding SectionB Soundness ExpandsSemantics ExistentialImport TraceSoundness; do
  [ -f Research/M2/$m.lean ] && lake env lean -o .lake/build/lib/lean/Research/M2/$m.olean Research/M2/$m.lean
done
lake env lean Research/M2/<Module>.lean    # prints the #print axioms lines
```

Compare the printed lines with VERIFIED-DECLARATIONS.csv. For #125, append `#print axioms Principia.PM_2_38` and `#print axioms Principia.PM_4_2` to a copy of Solution.lean and run `lake env lean` on that copy after `lake build Challenge`. The full suite is `./verify.sh`, as CI runs it. It needs a real `.lake` directory, not a symlink.
