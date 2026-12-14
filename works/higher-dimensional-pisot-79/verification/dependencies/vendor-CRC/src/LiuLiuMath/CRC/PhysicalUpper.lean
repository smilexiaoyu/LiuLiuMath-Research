import LiuLiuMath.CRC.BoundaryPhase
import LiuLiuMath.CRC.EndpointGap

/-! # A finite phase fibre bounds the persistent width from above -/
set_option autoImplicit false
noncomputable section

namespace LiuLiuMath.CRC.RealSubstitution.Charts
open Set Filter Topology
variable {A Y G : Type*} [TopologicalSpace Y] [MetricSpace G] {S : RealSubstitution A}
variable {T : S.Charts Y} {D : Phase G} {g : Y → G}

lemma matchInterior {x : Y} {p : S.lattice × A} {n : ℕ} {t s v : ℝ} {c : A}
    (ho : T.occ x p.1.val p.2) (hp : S.geometry.Covers t p)
    (hh : T.occ (T.move s (T.inflate n x)) v c)
    (hv : S.ρ^n * t - s ∈ Ico v (v + S.ℓ c)) :
    ∃ k, S.geometry.Crossing p n t k ∧ k.1.val - s = v ∧ k.2 = c := by
  let a : S.geometry.Mark := ⟨t,p,hp⟩
  let k := (Geometry.Mark.step^[n] a).tile
  have hc : S.geometry.Crossing p n t k := a.descendant_hit n
  have h := T.moved (T.inheritTile ho hc) s
  refine ⟨k,hc,T.unique h hh ?_ hv⟩
  have hb : k.1.val ≤ S.ρ^n * t ∧ S.ρ^n * t < k.1.val + S.ℓ k.2 := Geometry.Hit.covers hc
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

lemma scaled_inside {a b : ℝ} (hab : a < b) (v : ℝ)
    (hρ : 1 < S.ρ) {m : ℕ → ℕ} {s : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hs : ∀ n, |s n - S.ρ ^ (m n) * ((a+b)/2)| < S.ρ ^ (m n) * ((b-a)/4)) :
    ∀ᶠ n in atTop, (s n + v) / S.ρ^(m n) ∈ Ioo a b := by
  have hr : 0 < (b-a)/4 := by linarith
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt hρ).comp hm).eventually
    (eventually_gt_atTop (|v| / ((b-a)/4)))] with n hn
  have h : |v| < S.ρ^(m n) * ((b-a)/4) := (div_lt_iff₀ hr).mp hn
  obtain ⟨l,r⟩ := abs_lt.mp (hs n)
  obtain ⟨hl,hr'⟩ := abs_lt.mp h
  have p := pow_pos S.positive (m n)
  exact ⟨(lt_div_iff₀ p).mpr (by linarith), (div_lt_iff₀ p).mpr (by linarith)⟩

variable [Finite A]
lemma common_forces_index {d : ℕ} {K : Fin d → S.lattice × A}
    {a b : ℝ} (hab : a < b) (sep : ∀ t ∈ Ioo a b, S.geometry.Separated K t)
    (prim : Primitive S.σ) (pis : S.Conjugates) (hρ : 1 < S.ρ)
    (x : Fin d → Y) (hx : ∀ i, T.occ (x i) (K i).1.val (K i).2)
    {m : ℕ → ℕ} {s : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hs : ∀ n, |s n - S.ρ ^ (m n) * ((a+b)/2)| < S.ρ ^ (m n) * ((b-a)/4))
    {i j : Fin d} {z : Y}
    (hi : Tendsto (fun n => T.move (s n) (T.inflate (m n) (x i))) atTop (𝓝 z))
    (hj : Tendsto (fun n => T.move (s n) (T.inflate (m n) (x j))) atTop (𝓝 z)) :
    i = j := by
  obtain ⟨ε,he,gap⟩ := S.endpointGap prim pis K
  obtain ⟨u,c,hc,_,_⟩ := T.center z
  let v := u + S.ℓ c / 2
  let δ := min (S.ℓ c / 2) (ε / 2)
  have hd : 0 < δ := lt_min (half_pos (S.pos c)) (half_pos he)
  have loc := T.localMatch hc δ hd
  obtain ⟨n,ht,⟨w,hw,hw'⟩,w',hw₁,hw₁'⟩ :=
    ((scaled_inside hab v hρ hm hs).and ((hi.eventually loc).and (hj.eventually loc))).exists
  let t := (s n + v) / S.ρ^(m n)
  have inside {y : ℝ} (hy : |y-u| < δ) :
      S.ρ^(m n) * t - s n ∈ Ico y (y + S.ℓ c) := by
    have hy' := abs_lt.mp (hy.trans_le (min_le_left ..))
    unfold t v
    rw [mul_div_cancel₀ _ (pow_pos S.positive _).ne']
    exact ⟨by linarith [hy'.2],by linarith [hy'.1]⟩
  have hsep := sep t ht
  obtain ⟨k,hk,hk',ek⟩ := matchInterior (hx i) (hsep.1 i) hw (inside hw')
  obtain ⟨l,hl,hl',el⟩ := matchInterior (hx j) (hsep.1 j) hw₁ (inside hw₁')
  have small : |k.1.val - l.1.val| < ε := by
    obtain ⟨l₁,r₁⟩ := abs_lt.mp (hw'.trans_le (min_le_right ..))
    obtain ⟨l₂,r₂⟩ := abs_lt.mp (hw₁'.trans_le (min_le_right ..))
    rw [abs_lt]
    constructor <;> linarith
  have eq : k = l := Prod.ext (gap i j _ _ _ _ hk hl small) (ek.trans el.symm)
  exact hsep.2 i j _ _ hk (eq.symm ▸ hl)

variable [CompactSpace Y] [FirstCountableTopology Y] [CompactSpace G]

theorem Factor.upper (F : T.Factor D g) (hρ : 1 < S.ρ)
    (prim : Primitive S.σ) (pis : S.Conjugates) (proper : ProperEnds S.σ)
    {c : ℕ} (z₀ : G) (code : {y // g y = z₀} ↪ Fin c) :
    ∀ d ∈ S.geometry.widths, d ≤ c := by
  rintro d ⟨K,a,b,hab,hK⟩
  by_cases hd : d = 0
  · omega
  let o : Fin d := ⟨0,by omega⟩
  have realized (i : Fin d) : ∃ x, T.occ x (K i).1.val (K i).2 := by
    obtain ⟨x,hx⟩ := T.realizes (K i).2
    exact ⟨_,by simpa only [zero_sub,neg_neg] using T.moved hx (-(K i).1.val)⟩
  choose x hx using realized
  let f := fun n i => g (T.inflate n (x i))
  let u := fun n s i => T.move s (T.inflate n (x i))
  obtain ⟨m,s,z,hm,hs,hz,hf⟩ := D.joint_limit g F.cont z₀ S.ρ ((a+b)/2) ((b-a)/4)
    hρ (by linarith) f o (fun i => F.near hρ proper (hx i) (hx o)) u
    (fun _ _ _ => F.translation _ _)
  have inj : Function.Injective (fun i => code ⟨z i,hf i⟩) := by
    intro i j e
    have eq : z i = z j := congrArg Subtype.val (code.injective e)
    apply common_forces_index hab hK prim pis hρ x hx hm hs (tendsto_pi_nhds.mp hz i)
    rw [eq]
    exact tendsto_pi_nhds.mp hz j
  simpa using Fintype.card_le_of_injective _ inj

end LiuLiuMath.CRC.RealSubstitution.Charts
