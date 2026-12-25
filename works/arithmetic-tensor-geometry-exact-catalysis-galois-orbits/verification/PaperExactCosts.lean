-- SPDX-License-Identifier: Apache-2.0
import AmbientWidthCost
import ManuscriptJoint

/-! Exact joint statements for the paper's single and common determinantal costs.
The common sorted digit enumeration binds both the lower and upper conclusions.
No search for number-field or lattice data is implemented here. -/
open ATGV3.Center ATGV3.Joint NumberField IsDedekindDomain
namespace ATGV3.Minors
open ATGV3.JointState ATGV3.Realization ATGV3.Realization.Criterion
  ATGV3.Realization.OrbitEvaluation ATGV3.Upper.TourPlan ATGV3.Upper ATGV3.OrbitBound
  ATGV3.Upper.PairFrame ATGV3.Descent ATGV3.Rigidity
noncomputable section

/-- The ordinary sup norm of all integer entries; for the empty type the value is zero. -/
def paperEntryHeight {I : Type*} [Fintype I] (Z : Tensor ℤ I I I) : ℕ :=
  Finset.univ.sup (fun x : I × I × I => (Z x.1 x.2.1 x.2.2).natAbs)

private theorem le_paperEntryHeight {I : Type*} [Fintype I]
    (Z : Tensor ℤ I I I) (i j k : I) :
    (Z i j k).natAbs ≤ paperEntryHeight Z := by
  classical
  exact Finset.le_sup (s := Finset.univ)
    (f := fun x : I × I × I => (Z x.1 x.2.1 x.2.2).natAbs) (Finset.mem_univ (i,j,k))

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Fintype (FieldGroup F)]

set_option maxHeartbeats 4400000 in
/-- Paper, single-cost theorem: arbitrary cubic witnesses and the simultaneous
  sharp witness, height bound, and ambient minimum under the same hypotheses. -/
theorem paper_single_cost :
    ∃ K : ℕ, ∀ (E B : Type) [Field E] [NumberField E] [IsNormalClosure ℚ E F]
    [Fintype B] [DecidableEq B] (d m D H : ℕ)
    (R : Subring E) (hR : Submodule.span ℚ (R : Set E) = ⊤)
    (b : Module.Basis (Fin d) ℤ R) (ι : Fin d ≃ (E →ₐ[ℚ] F))
    (_ : H ≠ 0)
    (_ : ∀ j i, scaledInverse b (orderEmb R ι) (orderEmb_distinct R ι hR)
      (Equiv.refl (Fin d)) (H : ℤ) j i ∈ integerImage F)
    (a : R) (_ : a ≠ 0) (heavy : B) (_ : m = (orderNorm b a).natAbs)
    (_ : 1 < d) (_ : D ≠ 0) (_ : H.Coprime m) (_ : 1 < deficit m D)
    (_ : ∀ p : ℕ, p.Prime → p ∣ deficit m D →
      ∃ q : HeightOneSpectrum (RingOfIntegers F), (p : RingOfIntegers F) ∈ q.asIdeal ∧
      ∃ star : Fin d, ∀ i, i ≠ star → (fieldOrders F).v q (orderEmb R ι i a) = 0)
    (_ : Fintype.card B = d) (_ : H * budgetThreshold d m ∣ D)
    (_ : ∃ g : FieldGroup F, OneOrbit (permuteEmb ι g)),
    let n := Fintype.card (FieldGroup F)
    let f := n / d
    heavyMinimum R b a heavy m D = (n : WithTop ℕ) ∧ n = f * d ∧
    (∃ c : ℕ, IsLeast (allCubeHeights b a heavy m D n) c ∧
      deficit m D ^ (d - 1) ≤ n * c ^ 2 ∧ c ^ 2 ≤ K * deficit m D ^ (d - 1)) ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = n →
      ∀ Z : Tensor ℤ I I I, Z ≠ 0 →
      MatrixWitness (orderTable b (heavySource heavy (m : ℤ)))
        (orderTable b (fun _ : B => a)) (D : ℤ) Z →
      Three Z (fun A => ∀ r ≤ n, 0 < divisor A r ∧
        deficit m D ^ profile f id r ∣ divisor A r) ∧
        deficit m D ^ (d - 1) ≤ n * paperEntryHeight Z ^ 2) ∧
    ∃ Z : Tensor ℤ (FieldGroup F) (FieldGroup F) (FieldGroup F),
      Z ≠ 0 ∧ FullSupport (castTensor ℚ Z) ∧
      MatrixWitness (orderTable b (heavySource heavy (m : ℤ)))
        (orderTable b (fun _ : B => a)) (D : ℤ) Z ∧
      (∀ i j l, (Z i j l).natAbs ^ 2 ≤ K * deficit m D ^ (d - 1)) ∧
      Three Z (fun A =>
        (∀ r ≤ n, divisor A r = deficit m D ^ profile f id r) ∧
        (∀ r < n, divisor A (r+1) / divisor A r = deficit m D ^ (r / f))) := by
  classical
  obtain ⟨C,hC⟩ := single_cost_ambient (F := F)
  refine ⟨C,?_⟩
  intro E B _ _ _ _ _ d m D H R hR b ι hH hI a ha heavy hm hd hD cop hW hloc bl hu cyc n f
  obtain ⟨hmin,hdeg,hcost,hexact⟩ :=
    hC E B d m D H R hR b ι hH hI a ha heavy hm hd hD cop hW hloc bl hu cyc
  refine ⟨hmin,hdeg,hcost,?_,hexact⟩
  intro I _ _ hcard Z hz hw
  simpa only [hcard] using
    (single_lower (h := paperEntryHeight Z) R hR b ι hH hI a ha heavy hm hd hD cop hW
      hdeg hcard hloc Z hz hw (le_paperEntryHeight Z))

#print axioms paper_single_cost

set_option maxHeartbeats 4400000 in
/-- Paper, common-cost theorem: one sorted digit enumeration controls the
  universal lower bound and all exact minors of the single common sharp witness. -/
theorem paper_joint_cost :
    ∃ K : ℕ, ∀ (E B : Type) [Field E] [NumberField E] [IsNormalClosure ℚ E F]
    [Fintype B] [DecidableEq B] (d W H s : ℕ) (k : ℕ → ℕ)
    (R : Subring E) (hR : Submodule.span ℚ (R : Set E) = ⊤)
    (b : Module.Basis (Fin d) ℤ R) (ι : Fin d ≃ (E →ₐ[ℚ] F))
    (_ : H ≠ 0)
    (_ : ∀ j i, scaledInverse b (orderEmb R ι) (orderEmb_distinct R ι hR)
      (Equiv.refl (Fin d)) (H : ℤ) j i ∈ integerImage F)
    (β : R) (_ : β ≠ 0) (_ : orderNorm b β = (W : ℤ))
    (_ : 1 < d) (_ : H.Coprime W) (_ : 1 < W)
    (_ : 0 < s) (heavy : Fin s → B) (_ : Fintype.card B = d)
    (_ : Separated d k s)
    (_ : ∀ p : ℕ, p.Prime → p ∣ W →
      ∃ q : HeightOneSpectrum (RingOfIntegers F), (p : RingOfIntegers F) ∈ q.asIdeal ∧
      ∃ star : Fin d, ∀ i, i ≠ star → (fieldOrders F).v q (orderEmb R ι i β) = 0)
    (_ : ∃ g : FieldGroup F, OneOrbit (permuteEmb ι g)),
    let n := Fintype.card (FieldGroup F)
    let f := n / d
    let N := d ^ s * f
    let X := fun t : Fin s => orderTable b (heavySource (heavy t) (↑(W ^ (3 * d * k t)) : ℤ))
    let Y := fun t : Fin s => orderTable b (fun _ : B => β ^ (3 * d * k t))
    let D := fun t : Fin s => (↑(H * W ^ ((d - 1) * k t)) : ℤ)
    n = f*d ∧ N = n * d ^ (s - 1) ∧
    IsLeast (ambientWidths (B := fun _ : Fin s => B) X Y D) N ∧
    ambientMinimum (B := fun _ : Fin s => B) X Y D = (N : WithTop ℕ) ∧
    (∀ L, HasEffective (B := fun _ : Fin s => B) X Y D L ↔ N ≤ L) ∧
    (∀ (U V T : Type) [Fintype U] [Fintype V] [Fintype T] (Z : Tensor ℤ U V T), Z ≠ 0 →
      (∀ t : Fin s, ATGV3.Realization.Rectangular.MatrixWitness (X t) (Y t) (D t) Z) →
      N ≤ ATGV3.Center.Compression.rowRank Z ∧
      N ≤ ATGV3.Center.Compression.rowRank (fun j i k => Z i j k) ∧
      N ≤ ATGV3.Center.Compression.rowRank (fun k i j => Z i j k)) ∧
    (∃ c : ℕ, IsLeast (CommonHeights b β W H N k heavy) c ∧
      W ^ (3 * width d k s) ≤ N * c ^ 2 ∧ c ^ 2 ≤ K * W ^ (3 * width d k s)) ∧
    ∃ w, SortedDigits d k s w ∧ w 0 = 0 ∧ w (d ^ s - 1) = width d k s ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = N →
      ∀ Z : Tensor ℤ I I I, Z ≠ 0 →
      (∀ t : Fin s, MatrixWitness (X t) (Y t) (D t) Z) →
      Three Z (fun A => ∀ r ≤ N, 0 < divisor A r ∧ W ^ (3 * profile f w r) ∣ divisor A r) ∧
        W ^ (3 * width d k s) ≤ N * paperEntryHeight Z ^ 2) ∧
    ∃ g : FieldGroup F, orderOf g = d ∧ Fintype.card (State g s) = d ^ s * f ∧
    ∃ Z : Tensor ℤ (State g s) (State g s) (State g s),
    Z ≠ 0 ∧ FullSupport (castTensor ℚ Z) ∧
    (∀ t : Fin s, MatrixWitness
      (orderTable b (heavySource (heavy t) (↑(W ^ (3 * d * k t)) : ℤ)))
      (orderTable b (fun _ : B => β ^ (3 * d * k t))) (↑(H * W ^ ((d - 1) * k t)) : ℤ) Z) ∧
    (∀ i j l, (Z i j l).natAbs ^ 2 ≤ K * W ^ (3 * width d k s)) ∧
    Three Z (fun A =>
      (∀ r ≤ d ^ s * f, divisor A r = W ^ (3 * profile f w r)) ∧
      (∀ r < d ^ s * f, divisor A (r+1) / divisor A r = W ^ (3 * w (r / f)))) := by
  classical
  obtain ⟨C,hC⟩ := joint_cost_ambient (F := F)
  refine ⟨C,?_⟩
  intro E B _ _ _ _ _ d W H s k R hR b ι hH hI β hβ hn hd cop hW hs heavy bl sep loc cyc
    n f N X Y D
  obtain ⟨hdeg,hsz,hmin,ham,heff,hcost,w,hw,hw0,hwl,hexact⟩ :=
    hC E B d W H s k R hR b ι hH hI β hβ hn hd cop hW hs heavy bl sep loc cyc
  refine ⟨hdeg,hsz,hmin,ham,heff,?_,hcost,w,hw,hw0,hwl,?_,hexact⟩
  · intro U V T _ _ _ Z hz hall
    have lower := (heff (ATGV3.Center.Compression.effective Z)).1
      ⟨U,V,T,inferInstance,inferInstance,inferInstance,Z,hz,le_rfl,hall⟩
    simpa only [ATGV3.Center.Compression.effective, le_min_iff] using lower
  · intro I _ _ hcard Z hz hzw
    simpa only [hcard] using
      (joint_lower (h := paperEntryHeight Z) R hR b ι hH hI β hβ hn hd cop hW
        hdeg hs sep heavy hw hcard loc Z hz hzw (le_paperEntryHeight Z))

#print axioms paper_joint_cost
#print axioms paperEntryHeight
end
end ATGV3.Minors
