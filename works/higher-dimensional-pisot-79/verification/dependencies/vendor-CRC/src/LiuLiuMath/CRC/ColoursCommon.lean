import LiuLiuMath.CRC.ColoursPacket

/-!
# Local coincidence gives exact common cuts

Two packets complete throughout overlapping intervals can be compared
at any one generic time in the overlap. Match their c classes there,
then take a common generation of literal equality of the crossing tiles.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.Geometry.Generic
open Filter
variable {L A : Type*} [AddCommGroup L] {G : Geometry L A} {c : ℕ}
  (H : G.Generic c) {P Q : Patch L A c} {r s b d t : ℝ}

/-- On the indicated half-open interval only the generic times matter. -/
def CompleteOn (P : Patch L A c) (r b : ℝ) : Prop :=
  ∀ t ∈ H.good, r ≤ t → t < b → G.CompleteAt P t

namespace CompleteOn
variable {H}

lemma full (h : H.CompleteOn P r b) (hl : r ≤ t) (hu : t ≤ b) :
    H.tiles.FullTo P r t :=
  H.fullTo hl (fun y hy h₁ h₂ => h y hy h₁ (h₂.trans_le hu))

lemma move (h : H.CompleteOn P r b) (v : L) :
    H.CompleteOn (slide v P) (G.len v + r) (G.len v + b) := by
  intro y hy hl hu
  have hy' : y - G.len v ∈ H.good := by
    rw [sub_eq_add_neg,add_comm,← map_neg]
    exact H.shift _ hy
  have he := (h _ hy' (by linarith) (by linarith)).move v
  rwa [add_sub_cancel] at he

lemma expand (h : H.CompleteOn P r b) :
    H.CompleteOn (H.tiles.expand P) (G.ρ*r) (G.ρ*b) := by
  intro y hy hl hu
  have he : G.ρ * (y / G.ρ) = y := mul_div_cancel₀ _ G.positive.ne'
  have hy' : y / G.ρ ∈ H.good := (H.dilate _).mp (by rwa [he])
  have h' := H.complete_expand (h _ hy'
    ((mul_le_mul_iff_right₀ G.positive).mp (by rwa [he]))
    ((mul_lt_mul_iff_right₀ G.positive).mp (by rwa [he])))
  rwa [he] at h'

lemma level (h : H.CompleteOn P r b) (n : ℕ) :
    H.CompleteOn (H.tiles.level n P) (H.tiles.height n r) (H.tiles.height n b) := by
  induction n with
  | zero => simpa only [Tiles.level,Tiles.height,Function.iterate_zero_apply,pow_zero,one_mul]
      using h
  | succ n ih =>
    rw [Tiles.level,Function.iterate_succ_apply',Tiles.height,Tiles.height,pow_succ',
      mul_assoc,mul_assoc]
    exact ih.expand

end CompleteOn

lemma match_marks (ht : t ∈ H.good) {a b : Fin c → G.Mark}
    (ha : G.Reads P t a) (hb : G.Reads Q t b)
    (ia : Function.Injective (fun i => colour (a i)))
    (ib : Function.Injective (fun i => colour (b i))) :
    ∃ p : Equiv.Perm (Fin c), ∀ᶠ n in atTop,
      ∀ i, Mark.step^[n] (b i) = Mark.step^[n] (a (p i)) := by
  let e := H.code ht
  let f (i : Fin c) := e ⟨colour (a i),(ha i).1⟩
  let g (i : Fin c) := e ⟨colour (b i),(hb i).1⟩
  have hf : Function.Injective f :=
    fun _ _ h => ia (congrArg Subtype.val (e.injective h))
  have hg : Function.Injective g :=
    fun _ _ h => ib (congrArg Subtype.val (e.injective h))
  let u := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  let v := Equiv.ofBijective g ⟨hg,Finite.surjective_of_injective hg⟩
  let p := v.trans u.symm
  refine ⟨p,eventually_all.mpr ?_⟩
  intro i
  have he : g i = f (p i) := (u.apply_symm_apply (v i)).symm
  exact (colour_eq.mp (congrArg Subtype.val (e.injective he))).eventually

/-- A physical overlap replaces a dynamical comparison when separation
of the two packets is known on their respective generic intervals. -/
theorem common (hP : H.CompleteOn P r b) (hQ : H.CompleteOn Q s d)
    (overlap : max r s < min b d) : H.tiles.Common P r Q s := by
  obtain ⟨t,ht,hl,hu⟩ := H.dense.exists_between overlap
  obtain ⟨hr,hs⟩ := max_lt_iff.mp hl
  obtain ⟨hb,hd⟩ := lt_min_iff.mp hu
  obtain ⟨a,ha,ia⟩ := hP _ ht hr.le hb
  obtain ⟨f,hf,if'⟩ := hQ _ ht hs.le hd
  obtain ⟨p,hp⟩ := H.match_marks ht ha hf ia if'
  obtain ⟨n,hn⟩ := hp.exists
  have mono : Monotone (H.tiles.height n) :=
    fun _ _ h => mul_le_mul_of_nonneg_left h (pow_pos G.positive n).le
  refine ⟨n,H.tiles.height n t,fun i => (Mark.step^[n] (a i)).tile,p,
    (hP.level n).full (mono hr.le) (mono hb.le),
    (hQ.level n).full (mono hs.le) (mono hd.le),
    H.reads_crosses (H.reads_level ha n),?_⟩
  have he : (fun i => (Mark.step^[n] (f i)).tile) =
      (fun i => (Mark.step^[n] (a i)).tile) ∘ p := by
    funext i
    exact congrArg Mark.tile (hn i)
  rw [← he]
  exact H.reads_crosses (H.reads_level hf n)

end LiuLiuMath.CRC.Geometry.Generic
