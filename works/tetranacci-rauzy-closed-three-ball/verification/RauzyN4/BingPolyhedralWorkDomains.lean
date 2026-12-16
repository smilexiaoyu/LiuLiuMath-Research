import RauzyN4.BingFiniteDisjointThreeDomainAssembly
import RauzyN4.BingDisjointOpenDomainSaturation
import RauzyN4.BingPolyhedralWorkingDomain

/-!
Finite successive color passes on a genuine separating PL sphere.
Small disjoint windows within each pass can overlap windows of other passes.
The source radius loses at most one window diameter per pass. A filling on
the sphere gains at most one such diameter per pass. The ambient space in
which a loop is known to contract stays exactly the same.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingPolyhedralWorkDomains

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev patch (O : Set E) (p : E) (r : ℝ) := O ∩ ball p r
private abbrev inc {A B : Set E} (h : A ⊆ B) : C(↥A, ↥B) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

private theorem patch_mono (O : Set E) (p : E) {r R : ℝ} (h : r ≤ R) :
    patch O p r ⊆ patch O p R :=
  fun _ hx => ⟨hx.1, ball_subset_ball h hx.2⟩

private abbrev Ambient (S A M : Set E) (h : A ⊆ M) : Prop :=
  ∀ γ : C(loopCircle, ↥(S ∩ A)),
    ((inc (show S ∩ A ⊆ M from fun _ hx => h hx.2)).comp γ).Nullhomotopic

private abbrev Surface (S A M B : Set E) (h : A ⊆ M) (hAB : A ⊆ B) : Prop :=
  ∀ γ : C(loopCircle, ↥(S ∩ A)),
    ((inc (show S ∩ A ⊆ M from fun _ hx => h hx.2)).comp γ).Nullhomotopic →
    ((inc (show S ∩ A ⊆ S ∩ B from fun _ hx => ⟨hx.1, hAB hx.2⟩)).comp γ).Nullhomotopic

private theorem ambient_mono {S A A' M : Set E} {ha : A ⊆ M} {ha' : A' ⊆ M}
    (h : A' ⊆ A) (hn : Ambient S A M ha) : Ambient S A' M ha' :=
  fun γ => hn ((inc (show S ∩ A' ⊆ S ∩ A from fun _ hx => ⟨hx.1, h hx.2⟩)).comp γ)

private theorem surface_mono {S A A' M B B' : Set E} {ha : A ⊆ M} {ha' : A' ⊆ M}
    {hab : A ⊆ B} {hab' : A' ⊆ B'} (hh : A' ⊆ A) (hh' : B ⊆ B')
    (hn : Surface S A M B ha hab) : Surface S A' M B' ha' hab' := by
  intro γ hγ
  have h := hn ((inc (show S ∩ A' ⊆ S ∩ A from fun _ hx => ⟨hx.1, hh hx.2⟩)).comp γ) hγ
  exact h.comp_right (inc (show S ∩ B ⊆ S ∩ B' from fun _ hx => ⟨hx.1, hh' hx.2⟩))

private structure Buffer (S T O : Set E) (w : ℝ) : Prop where
  ambient : ∀ (p : E) (r : ℝ) (M : Set E)
    (h₀ : patch O p (r+w) ⊆ M) (h₁ : patch O p r ⊆ M),
    Ambient S (patch O p (r+w)) M h₀ → Ambient T (patch O p r) M h₁
  surface : ∀ (p : E) (r R : ℝ) (M : Set E) (h : r+w ≤ R) (h' : r ≤ R+w)
    (h₀ : patch O p (r+w) ⊆ M) (h₁ : patch O p r ⊆ M),
    Surface S (patch O p (r+w)) M (patch O p R) h₀ (patch_mono O p h) →
    Surface T (patch O p r) M (patch O p (R+w)) h₁ (patch_mono O p h')

private theorem zero_buffer (S O : Set E) : Buffer S S O 0 := by
  constructor
  · intro p r M h₀ h₁ h
    exact ambient_mono (patch_mono O p (by linarith : r ≤ r+0)) h
  · intro p r R M _ _ _ _ h
    exact surface_mono (patch_mono O p (by linarith : r ≤ r+0))
      (patch_mono O p (by linarith : R ≤ R+0)) h

private theorem compose_buffer {S T Q O : Set E} {v w : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (h₀ : Buffer S T O v) (h₁ : Buffer T Q O w) :
    Buffer S Q O (v+w) := by
  constructor
  · intro p r M hM hM' h
    have hmid := (patch_mono O p (by linarith : r+w ≤ r+(v+w))).trans hM
    apply h₁.ambient p r M hmid hM'
    have hin := (patch_mono O p (by linarith : r+w+v ≤ r+(v+w))).trans hM
    exact h₀.ambient p (r+w) M hin hmid
      (ambient_mono (patch_mono O p (by linarith : r+w+v ≤ r+(v+w))) h)
  · intro p r R M hs ht hM hM' h
    have hmid := (patch_mono O p (by linarith : r+w ≤ r+(v+w))).trans hM
    have hin := (patch_mono O p (by linarith : r+w+v ≤ r+(v+w))).trans hM
    have first := h₀.surface p (r+w) R M (by linarith) (by linarith) hin hmid
      (surface_mono (patch_mono O p (by linarith : r+w+v ≤ r+(v+w))) (Subset.rfl) h)
    have second := h₁.surface p r (R+v) M (by linarith) (by linarith) hmid hM' first
    exact surface_mono (Subset.rfl) (patch_mono O p (by linarith : R+v+w ≤ R+(v+w))) second

private theorem saturated_patch {n : ℕ} {O : Set E} (hO : IsOpen O)
    (U : Fin n → Set E) (hU : ∀ i, IsOpen (U i)) (hUO : ∀ i, U i ⊆ O)
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    {w : ℝ} (hw : 0 < w) (hsmall : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < w)
    (p : E) (r : ℝ) :
    ∃ A : Set E, IsOpen A ∧ patch O p r ⊆ A ∧ A ⊆ patch O p (r+w) ∧
      ∀ i, U i ⊆ A ∨ Disjoint (U i) A := by
  obtain ⟨A, heq, ho, hsub, hall, _, _, _, _⟩ :=
    BingDisjointOpenDomainSaturation.exists_open_idempotent_saturation_of_disjoint_small_family
      U hU hd (hO.inter (isOpen_ball : IsOpen (ball p r))) hw hsmall
  refine ⟨A, ho, hsub, ?_, hall⟩
  intro x hx
  rw [heq] at hx
  rcases hx with hx | hx
  · exact patch_mono O p (by linarith) hx
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨y, hy, hyo, hyr⟩ := hi
    refine ⟨hUO i hxi, ?_⟩
    exact (dist_triangle x y p).trans_lt (by linarith [hsmall i x hxi y hy, mem_ball.mp hyr])

private abbrev Terminal (T U : Set E) : Prop := ∀ γ : C(loopCircle, ↥(T ∩ U)),
  ((inc (show T ∩ U ⊆ U from inter_subset_right)).comp γ).Nullhomotopic → γ.Nullhomotopic

private theorem one_pass {n : ℕ} {S O : Set E} {a b : E} (hS : IsPLSphere 2 S)
    (hSO : S ⊆ O) (hO : IsOpen O) (hsep : Separates S {a} {b}) (ha : a ∉ O) (hb : b ∉ O)
    (U : Fin n → Set E) (hU : ∀ i, IsOpen (U i)) (hUO : ∀ i, U i ⊆ O)
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hp : ∀ i, ∀ X : Set E, IsPLSphere 2 X → X ⊆ O → IsPolyhedron (X \ U i))
    {w : ℝ} (hw : 0 < w) (hsmall : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < w) :
    ∃ T : Set E, IsPLSphere 2 T ∧ T ⊆ O ∧ Separates T {a} {b} ∧
      (∀ i, Terminal T (U i)) ∧ Buffer S T O w := by
  obtain ⟨T, hT, hTO, _, hs, hterminal, href, hamb⟩ :=
    BingFiniteDisjointThreeDomainAssembly.exists_common_terminal_sphere_preserving_all_three_domain_controls
      n Finset.univ U O S hS hSO (fun i _ => hU i) (fun i _ => hUO i)
      (fun _ _ _ _ h => hd h) (fun i _ => hp i) hsep
      (fun i _ hx => ha (hUO i hx)) (fun i _ hx => hb (hUO i hx))
  refine ⟨T, hT, hTO, hs, fun i => hterminal i (Finset.mem_univ _), ?_⟩
  constructor
  · intro p r M hin hout old
    obtain ⟨A, ho, hsrc, hdst, hwhole⟩ := saturated_patch hO U hU hUO hd hw hsmall p r
    have hx : Ambient S A M (hdst.trans hin) := ambient_mono hdst old
    have hn : Ambient T A M (hdst.trans hin) := hamb A M ho (hdst.trans hin) (fun i _ => hwhole i) hx
    exact ambient_mono (ha := hdst.trans hin) hsrc hn
  · intro p r R M hs' _ hin _ old
    obtain ⟨A, ha', hra, hAr, hwA⟩ := saturated_patch hO U hU hUO hd hw hsmall p r
    obtain ⟨B, _, hRB, hBR, hwB⟩ := saturated_patch hO U hU hUO hd hw hsmall p R
    have hab := (hAr.trans (patch_mono O p hs')).trans hRB
    have hx : Surface S A M B (hAr.trans hin) hab := surface_mono hAr hRB old
    have hn : Surface T A M B (hAr.trans hin) hab :=
      href A M B ha' (hAr.trans hin) hab (fun i _ => hwA i) (fun i _ => hwB i) hx
    exact surface_mono (ha := hAr.trans hin) (hab := hab) hra hBR hn

/-- Construct the domains and the actual PL spheres for all successive colors.
The two implications quantify over the same unchanged ambient target M.
Only windows of the same color must be disjoint. -/
theorem exists_fixed_buffered_colored_terminal_spheres
    {n k : ℕ} (C V : Fin k → Fin n → Set E)
    (hC : ∀ j i, IsCompact (C j i)) (hV : ∀ j i, IsOpen (V j i))
    (hCV : ∀ j i, C j i ⊆ V j i)
    (hdis : ∀ j, Pairwise fun i l => Disjoint (V j i) (V j l))
    {w : ℝ} (hw : 0 < w) (hsmall : ∀ j i, ∀ x ∈ V j i, ∀ y ∈ V j i, dist x y < w)
    :
    ∃ W : Fin k → Fin n → Set E,
      (∀ j i, IsOpen (W j i) ∧ C j i ⊆ W j i ∧ IsCompact (closure (W j i)) ∧
        closure (W j i) ⊆ V j i ∧ ∀ O X : Set E, IsPLSphere 2 X → X ⊆ O →
          IsPolyhedron (X \ (W j i ∩ O))) ∧
      ∀ (O S : Set E), IsOpen O → IsPLSphere 2 S → S ⊆ O →
      ∀ a b : E, Separates S {a} {b} → a ∉ O → b ∉ O →
      ∃ T : ℕ → Set E,
      T 0 = S ∧ (∀ m ≤ k, IsPLSphere 2 (T m) ∧ T m ⊆ O ∧ Separates (T m) {a} {b}) ∧
      (∀ j : Fin k, ∀ i, Terminal (T (j.val+1)) (W j i ∩ O)) ∧
      (∀ (m : ℕ) (_ : m ≤ k) (p : E) (r : ℝ) (M : Set E)
        (h₀ : patch O p (r+(m:ℝ)*w) ⊆ M) (h₁ : patch O p r ⊆ M),
        Ambient S (patch O p (r+(m:ℝ)*w)) M h₀ → Ambient (T m) (patch O p r) M h₁) ∧
      (∀ (m : ℕ) (_ : m ≤ k) (p : E) (r R : ℝ) (M : Set E)
        (h : r+(m:ℝ)*w ≤ R) (h' : r ≤ R+(m:ℝ)*w)
        (h₀ : patch O p (r+(m:ℝ)*w) ⊆ M) (h₁ : patch O p r ⊆ M),
        Surface S (patch O p (r+(m:ℝ)*w)) M (patch O p R) h₀ (patch_mono O p h) →
        Surface (T m) (patch O p r) M (patch O p (R+(m:ℝ)*w)) h₁ (patch_mono O p h')) := by
  classical
  choose W hWopen hCW hcomp hWV hcut using fun j i =>
    BingPolyhedralWorkingDomain.exists_open_working_domain_with_universal_polyhedral_complements
      (hC j i) (hV j i) (hCV j i)
  refine ⟨W, fun j i => ⟨hWopen j i, hCW j i, hcomp j i, hWV j i,
    fun O X hX hXO => hcut j i O X hX.isPolyhedron hXO⟩, ?_⟩
  intro O S hO hS hSO a b hsep ha hb
  let U (j : Fin k) (i : Fin n) := W j i ∩ O
  have hUV (j : Fin k) (i : Fin n) : U j i ⊆ V j i := fun _ hx => hWV j i (subset_closure hx.1)
  let Good (X : Set E) := IsPLSphere 2 X ∧ X ⊆ O ∧ Separates X {a} {b}
  have step (j : Fin k) (X : {X // Good X}) :
      ∃ Y : {X // Good X}, (∀ i, Terminal Y.val (U j i)) ∧ Buffer X.val Y.val O w := by
    obtain ⟨Y, hY, hYO, hs, ht, hbuf⟩ := one_pass X.property.1 X.property.2.1 hO X.property.2.2 ha hb
      (U j) (fun i => (hWopen j i).inter hO) (fun _ => inter_subset_right)
      (fun {i l} h => (hdis j h).mono (hUV j i) (hUV j l))
      (fun i X hX hXO => hcut j i O X hX.isPolyhedron hXO)
      hw (fun i x hx y hy => hsmall j i x (hUV j i hx) y (hUV j i hy))
    exact ⟨⟨Y,hY,hYO,hs⟩, ht, hbuf⟩
  let state : ℕ → {X // Good X} := Nat.rec ⟨S,hS,hSO,hsep⟩
    (fun j X => if h : j < k then (step ⟨j,h⟩ X).choose else X)
  have stage (j : ℕ) (hj : j < k) :
      (∀ i, Terminal (state (j+1)).val (U ⟨j,hj⟩ i)) ∧
        Buffer (state j).val (state (j+1)).val O w := by
    change (∀ i, Terminal (if h : j < k then (step ⟨j,h⟩ (state j)).choose else (state j)).val
        (U ⟨j,hj⟩ i)) ∧ _
    simpa only [state, Nat.rec_add_one, dif_pos hj] using
      (step ⟨j,hj⟩ (state j)).choose_spec
  have accumulated (m : ℕ) (hm : m ≤ k) : Buffer S (state m).val O ((m:ℝ)*w) := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact zero_buffer S O
    | succ m ih =>
      have hb := compose_buffer (by positivity : 0 ≤ (m:ℝ)*w) hw.le (ih (by omega)) (stage m (by omega)).2
      simpa [Nat.cast_succ, add_mul] using hb
  exact ⟨fun m => (state m).val, rfl, fun m _ => (state m).property,
    fun j => (stage j.val j.isLt).1, fun m hm => (accumulated m hm).ambient,
    fun m hm => (accumulated m hm).surface⟩

end RauzyN4.BingPolyhedralWorkDomains
