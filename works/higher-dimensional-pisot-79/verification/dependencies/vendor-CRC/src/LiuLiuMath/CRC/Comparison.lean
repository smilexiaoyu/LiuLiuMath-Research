import LiuLiuMath.CRC.Levels
import LiuLiuMath.CRC.Phase

/-!
# Comparing two complete packets at one fibre

In a common recentering limit, the two arrays of limit tilings are
injective. A code for the fibre pairs them. Finite return offsets turn
the resulting limit coincidences into exact labelled crossings.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Filter Topology
variable {L T A G Y : Type*} [AddCommGroup L] [AddAction L T]
  [MetricSpace G] [TopologicalSpace Y] {c : ℕ}

abbrev Slots (c : ℕ) := Bool × Fin c

namespace Tiles
variable (S : Tiles L T A)

/-- At a simultaneous local limit choose a common interior point.
For equal limit tilings the crossing labels agree eventually and their
offsets tend to zero in a finite set. Different rows of one packet use
different labelled tiles. -/
def LocalRead (P : Patch L A c) (r : ℝ) (Q : Patch L A c) (s : ℝ)
    (m : ℕ → ℕ) (z : Slots c → Y) : Prop :=
  ∃ (w : ℕ → ℝ) (K : ℕ → Slots c → L × A),
    (∀ᶠ n in atTop,
      S.FullTo (S.level (m n) P) (S.height (m n) r) (w n) ∧
      S.FullTo (S.level (m n) Q) (S.height (m n) s) (w n) ∧
      S.Crosses (S.level (m n) P) (w n) (fun i => K n (false,i)) ∧
      S.Crosses (S.level (m n) Q) (w n) (fun i => K n (true,i)) ∧
      ∀ b, Function.Injective (fun i => K n (b,i))) ∧
    ∀ i j, z i = z j →
      (∀ᶠ n in atTop, (K n i).2 = (K n j).2) ∧
      Set.Finite (Set.range (fun n => S.D.len (K n i).1 - S.D.len (K n j).1)) ∧
      Tendsto (fun n => S.D.len (K n i).1 - S.D.len (K n j).1) atTop (𝓝 0)

/-- Local dynamical hypotheses on two finite patches. They involve
no choice of a pairing, common level, rank, or arithmetic conclusion. -/
def Compare (D : Phase G) (g : Y → G)
    (P : Patch L A c) (r : ℝ) (Q : Patch L A c) (s : ℝ) : Prop :=
  ∃ (u δ : ℝ) (x : ℕ → Slots c → G) (y : ℕ → ℝ → Slots c → Y),
    0 < δ ∧
    (∀ i j, Tendsto (fun n => dist (x n i) (x n j)) atTop (𝓝 0)) ∧
    (∀ n t i, g (y n t i) = D.move t (x n i)) ∧
    ∀ (m : ℕ → ℕ) (t : ℕ → ℝ) (z : Slots c → Y), Tendsto m atTop atTop →
      (∀ n, |t n - S.ρ ^ (m n) * u| < S.ρ ^ (m n) * δ) →
      Tendsto (fun n => y (m n) (t n)) atTop (𝓝 z) →
      S.LocalRead P r Q s m z

omit [MetricSpace G] [TopologicalSpace Y] in
lemma common_of_read {P Q : Patch L A c} {r s : ℝ} {m : ℕ → ℕ} {z : Slots c → Y}
    (h : S.LocalRead P r Q s m z)
    (g : Y → G) (a : G) (code : {y // g y = a} → Fin c) (hcode : Function.Injective code)
    (hz : ∀ i, g (z i) = a) :
    S.Common P r Q s := by
  obtain ⟨w,K,hK,hzK⟩ := h
  have he : ∀ᶠ n in atTop, ∀ i j, z i = z j → K n i = K n j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : z i = z j
    · obtain ⟨hlab,hfin,hlim⟩ := hzK i j h
      have ho := exact_of_finite_offsets hfin (fun n => Set.mem_range_self n) hlim
      filter_upwards [hlab,ho] with n hn hd
      exact fun _ => Prod.ext (S.D.faithful (sub_eq_zero.mp hd)) hn
    · exact Eventually.of_forall fun _ hh => False.elim (h hh)
  obtain ⟨n,⟨hP,hQ,h₁,h₂,hi⟩,heq⟩ := (hK.and he).exists
  let f (b : Bool) (i : Fin c) := code ⟨z (b,i),hz (b,i)⟩
  have pair (b d : Bool) (i j : Fin c) (h : f b i = f d j) :
      K n (b,i) = K n (d,j) := heq _ _ (congrArg Subtype.val (hcode h))
  have hinj (b : Bool) : Function.Injective (f b) :=
    fun i j h => hi b (pair b b i j h)
  let e (b : Bool) := Equiv.ofBijective (f b) ⟨hinj b, Finite.surjective_of_injective (hinj b)⟩
  let p := (e true).trans (e false).symm
  have hh : (fun i => K n (true,i)) = (fun i => K n (false,i)) ∘ p := by
    funext i
    exact pair true false i (p i) ((e false).apply_symm_apply (e true i)).symm
  rw [hh] at h₂
  exact ⟨m n,w n,_,p,hP,hQ,h₁,h₂⟩

variable [CompactSpace G] [CompactSpace Y] [FirstCountableTopology Y]

theorem common_of_comparison (D : Phase G) (g : Y → G) (hg : Continuous g)
    (a : G) (code : {y // g y = a} → Fin c) (hcode : Function.Injective code)
    (hc : 0 < c) (hρ : 1 < S.ρ) {P Q : Patch L A c} {r s : ℝ}
    (h : S.Compare D g P r Q s) : S.Common P r Q s := by
  obtain ⟨u,δ,x,y,hδ,near,factor,loc⟩ := h
  let i₀ : Slots c := (false,⟨0,hc⟩)
  obtain ⟨m,t,z,hm,ht,hz,hg'⟩ :=
    D.joint_limit g hg a S.ρ u δ hρ hδ x i₀ (fun i => near i i₀) y factor
  exact S.common_of_read (loc m t z hm ht hz) g a code hcode hg'

end Tiles
end LiuLiuMath.CRC
