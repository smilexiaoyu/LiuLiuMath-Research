/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The standard local matching topology on the full legal rectangle hull.
One common small physical translation is used for all tile types.
-/
import LegalRectangles
import PhysicalWindows

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Native

open Pisot79.Rule
open LiuLiuMath.CRC
open LiuLiuMath.CRC.Suspension
open Set Filter Topology

def shiftPatch (s : Plane) (T : RectanglePatch) : RectanglePatch :=
  {t | (t.1,t.2+s) ∈ T}

def Agree (T U : RectanglePatch) (R : ℝ) : Prop :=
  ∀ i (a : Plane), ‖a‖ ≤ R → ((i,a) ∈ T ↔ (i,a) ∈ U)

def Match (T U : Omega) (R ε : ℝ) : Prop :=
  ∃ s : Plane, ‖s‖ < ε ∧ Agree T.val (shiftPatch s U.val) R

theorem Match.mono {T U : Omega} {R B ε δ : ℝ}
    (h : Match T U R ε) (hB : B ≤ R) (hδ : ε ≤ δ) : Match T U B δ := by
  obtain ⟨s,hs,ha⟩ := h
  exact ⟨s,hs.trans_le hδ,fun i a h => ha i a (h.trans hB)⟩

theorem Match.refl (T : Omega) (R : ℝ) {ε : ℝ} (hε : 0 < ε) : Match T T R ε :=
  ⟨0,by simpa using hε,by simp [Agree,shiftPatch]⟩

instance : TopologicalSpace Omega where
  IsOpen s := ∀ T ∈ s, ∃ R ε : ℝ, 0 < ε ∧ ∀ U, Match T U R ε → U ∈ s
  isOpen_univ := fun _ _ => ⟨0,1,zero_lt_one,fun _ _ => mem_univ _⟩
  isOpen_inter := by
    intro s t hs ht U hU
    obtain ⟨R,ε,hε,he⟩ := hs U hU.1
    obtain ⟨B,δ,hδ,hd⟩ := ht U hU.2
    exact ⟨max R B,min ε δ,lt_min hε hδ,fun V m =>
      ⟨he V (m.mono (le_max_left _ _) (min_le_left _ _)),
        hd V (m.mono (le_max_right _ _) (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    intro s hs U hU
    obtain ⟨t,ht,hu⟩ := mem_sUnion.mp hU
    obtain ⟨R,ε,hε,he⟩ := hs t ht U hu
    exact ⟨R,ε,hε,fun V h => mem_sUnion.mpr ⟨t,ht,he V h⟩⟩

theorem isOpen_match (U : Omega) (R ε : ℝ) : IsOpen {V | Match U V R ε} := by
  rintro V ⟨t,ht,he⟩
  refine ⟨R+‖t‖,ε-‖t‖,sub_pos.mpr ht,?_⟩
  rintro W ⟨s,hs,hf⟩
  refine ⟨t+s,(norm_add_le _ _).trans_lt (by linarith),?_⟩
  intro i a ha
  change (i,a) ∈ U.val ↔ (i,a+(t+s)) ∈ W.val
  rw [← add_assoc]
  exact (he i a ha).trans (hf i (a+t) (norm_add_le_of_le ha le_rfl))

theorem match_mem_nhds (U : Omega) (R ε : ℝ) (hε : 0 < ε) :
    {V | Match U V R ε} ∈ 𝓝 U :=
  (isOpen_match U R ε).mem_nhds (Match.refl U R hε)

theorem native_tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → Omega} {U : Omega} :
    Tendsto f l (𝓝 U) ↔ ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in l, Match U (f n) R ε := by
  refine ⟨fun ht R ε hε => ht (match_mem_nhds U R ε hε),?_⟩
  intro h s hs
  obtain ⟨V,hV,ho,hw⟩ := mem_nhds_iff.mp hs
  obtain ⟨R,ε,hε,he⟩ := ho U hw
  exact (h R ε hε).mono fun i hi => hV (he (f i) hi)

theorem finite_native_window (T : Omega) (R : ℝ) :
    {t ∈ T.val | ‖t.2‖ ≤ R}.Finite := by
  obtain ⟨p,rfl⟩ := nativeMap_surjective T
  exact rectanglePatch_finite_window p R

private theorem included_of_inseparable (U V : Omega)
    (h : ∀ R ε : ℝ, 0 < ε → ∃ W, Match U W R ε ∧ Match V W R ε) : U.val ⊆ V.val := by
  rintro ⟨i,a⟩ ha
  let F := {x : Plane | (i,x) ∈ V.val ∧ ‖x-a‖ ≤ 1}
  have hf : F.Finite := by
    apply ((finite_native_window V (‖a‖+1)).image Prod.snd).subset
    rintro x ⟨hx,hr⟩
    refine ⟨(i,x),⟨hx,?_⟩,rfl⟩
    have hn := norm_add_le_of_le hr (le_refl ‖a‖)
    rw [sub_add_cancel] at hn
    linarith
  suffices a ∈ closure F from (show a ∈ F from hf.isClosed.closure_eq ▸ this).1
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨W,⟨s,hs,hu⟩,⟨t,ht,hv⟩⟩ := h (‖a‖+1) (min ε 1/2)
    (half_pos (lt_min hε zero_lt_one))
  have hst : ‖s-t‖ < min ε 1 := (norm_sub_le _ _).trans_lt (by linarith)
  have hle := hst.le.trans (min_le_right _ _)
  refine ⟨a+(s-t),⟨(hv i _ (norm_add_le_of_le le_rfl hle)).mpr ?_,by simpa using hle⟩,?_⟩
  · change (i,a+(s-t)+t) ∈ W.val
    rw [add_assoc,sub_add_cancel]
    exact (hu i a (by linarith)).mp ha
  · rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact hst.trans_le (min_le_left _ _)

instance : T2Space Omega := by
  rw [t2Space_iff]
  intro U V hne
  by_contra h
  have hm (R ε : ℝ) (hε : 0 < ε) : ∃ W, Match U W R ε ∧ Match V W R ε := by
    by_contra hn
    exact h ⟨_,_,isOpen_match U R ε,isOpen_match V R ε,Match.refl U R hε,Match.refl V R hε,
      disjoint_left.mpr fun W h₁ h₂ => hn ⟨W,h₁,h₂⟩⟩
  apply hne
  exact Subtype.ext (Subset.antisymm (included_of_inseparable U V hm)
    (included_of_inseparable V U fun R ε he => by
      obtain ⟨W,h₁,h₂⟩ := hm R ε he
      exact ⟨W,h₂,h₁⟩))

abbrev ArcPair := (CoverSequence × unitInterval) × (CoverSequence × unitInterval)

def arcProduct (p : ArcPair) : X × X := (physicalArc p.1,physicalArc p.2)

def heightDifference (p q : ArcPair) : Plane :=
  (physicalHeight p.1-physicalHeight q.1,physicalHeight p.2-physicalHeight q.2)

theorem agree_from_windows (N : ℕ) (p q : ArcPair)
    (hx : WindowAgree N p.1.1 q.1.1) (hy : WindowAgree N p.2.1 q.2.1)
    (R : ℝ) (hN : R + phi < N) :
    Agree (nativeMap (arcProduct p)).val
      (shiftPatch (heightDifference p q) (nativeMap (arcProduct q)).val) R := by
  intro i a ha
  have h₁ : |a.1| ≤ R := (norm_fst_le a).trans ha
  have h₂ : |a.2| ≤ R := (norm_snd_le a).trans ha
  change (∃ g h : G, OccX (physicalArc p.1) a.1 (i.1,g) ∧
    OccX (physicalArc p.2) a.2 (i.2.1,h) ∧ relative g h = i.2.2) ↔
    ∃ g h : G, OccX (physicalArc q.1) (a.1+(physicalHeight p.1-physicalHeight q.1)) (i.1,g) ∧
      OccX (physicalArc q.2) (a.2+(physicalHeight p.2-physicalHeight q.2)) (i.2.1,h) ∧
      relative g h = i.2.2
  constructor
  · rintro ⟨g,h,hg,hh,he⟩
    exact ⟨g,h,(occurrence_agrees N p.1 q.1 hx R a.1 hN h₁ _).mp hg,
      (occurrence_agrees N p.2 q.2 hy R a.2 hN h₂ _).mp hh,he⟩
  · rintro ⟨g,h,hg,hh,he⟩
    exact ⟨g,h,(occurrence_agrees N p.1 q.1 hx R a.1 hN h₁ _).mpr hg,
      (occurrence_agrees N p.2 q.2 hy R a.2 hN h₂ _).mpr hh,he⟩

theorem continuous_nativeArc : Continuous (nativeMap ∘ arcProduct) := by
  rw [continuous_def]
  intro O hO
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨R,ε,hε,hM⟩ := hO (nativeMap (arcProduct p)) hp
  obtain ⟨N,hN⟩ := exists_nat_gt (R+phi)
  have h₁ : {q : ArcPair | WindowAgree N p.1.1 q.1.1} ∈ 𝓝 p :=
    ((windowAgree_isOpen N p.1.1).preimage (continuous_fst.comp continuous_fst)).mem_nhds
      (fun _ _ _ => rfl)
  have h₂ : {q : ArcPair | WindowAgree N p.2.1 q.2.1} ∈ 𝓝 p :=
    ((windowAgree_isOpen N p.2.1).preimage (continuous_fst.comp continuous_snd)).mem_nhds
      (fun _ _ _ => rfl)
  have hd : Continuous (heightDifference p) :=
    (continuous_const.sub (continuous_physicalHeight.comp continuous_fst)).prodMk
      (continuous_const.sub (continuous_physicalHeight.comp continuous_snd))
  have h₃ : {q : ArcPair | ‖heightDifference p q‖ < ε} ∈ 𝓝 p :=
    (isOpen_lt hd.norm continuous_const).mem_nhds (by simpa [heightDifference] using hε)
  filter_upwards [h₁,h₂,h₃] with q hq₁ hq₂ hq₃
  exact hM _ ⟨heightDifference p q,hq₃,agree_from_windows N p q hq₁ hq₂ R hN⟩

theorem continuous_arcProduct : Continuous arcProduct :=
  (continuous_physicalArc.comp continuous_fst).prodMk
    (continuous_physicalArc.comp continuous_snd)

theorem arcProduct_surjective : Function.Surjective arcProduct := by
  intro p
  obtain ⟨x,s,hx⟩ := arc_surjective (symbolic cover.σ).shift cover.physicalRoof p.1
  obtain ⟨y,t,hy⟩ := arc_surjective (symbolic cover.σ).shift cover.physicalRoof p.2
  exact ⟨((x,s),(y,t)),Prod.ext hx hy⟩

theorem arcProduct_isQuotientMap : IsQuotientMap arcProduct :=
  continuous_arcProduct.isClosedMap.isQuotientMap continuous_arcProduct arcProduct_surjective

theorem continuous_nativeMap : Continuous nativeMap :=
  arcProduct_isQuotientMap.continuous_iff.mpr continuous_nativeArc

instance : CompactSpace Omega :=
  nativeMap_surjective.compactSpace continuous_nativeMap

instance : Nonempty Omega := ⟨nativeMap (Classical.arbitrary X,Classical.arbitrary X)⟩

theorem shift_rectanglePatch (p : X × X) (s : Plane) :
    shiftPatch s (rectanglePatch p) = rectanglePatch (flowX s.1 p.1,flowX s.2 p.2) := by
  ext t
  exact (rectanglePatch_move p s t).symm

def translateNative (s : Plane) (T : Omega) : Omega :=
  ⟨shiftPatch s T.val,by
    obtain ⟨p,rfl⟩ := nativeMap_surjective T
    rw [show (nativeMap p).val = rectanglePatch p from rfl,shift_rectanglePatch]
    exact rectanglePatch_legal _⟩

@[simp] theorem translateNative_zero (T : Omega) : translateNative 0 T = T := by
  apply Subtype.ext
  ext t
  simp [translateNative,shiftPatch]

theorem translateNative_add (s t : Plane) (T : Omega) :
    translateNative (s+t) T = translateNative s (translateNative t T) := by
  apply Subtype.ext
  ext d
  simp [translateNative,shiftPatch,add_assoc]

instance : AddAction Plane Omega where
  vadd := translateNative
  zero_vadd := translateNative_zero
  add_vadd := translateNative_add

theorem native_vadd_anchor (s : Plane) (T : Omega) (i : RectangleLabel) (a : Plane) :
    (i,a) ∈ (s +ᵥ T).val ↔ (i,a+s) ∈ T.val := Iff.rfl

theorem nativeMap_physical (s : Plane) (x y : X) :
    nativeMap (s.1 +ᵥ x,s.2 +ᵥ y) = s +ᵥ nativeMap (x,y) := by
  apply Subtype.ext
  exact (shift_rectanglePatch (x,y) s).symm

theorem continuous_nativeTranslation :
    Continuous (fun p : Plane × Omega => p.1 +ᵥ p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨t,U⟩ => native_tendsto_iff.mpr ?_
  intro R ε hε
  have ht : ∀ᶠ z : Plane × Omega in 𝓝 (t,U), dist z.1 t < ε/2 :=
    (continuous_fst.tendsto (t,U)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have hU : ∀ᶠ z : Plane × Omega in 𝓝 (t,U), Match U z.2 (R+‖t‖) (ε/2) :=
    (continuous_snd.tendsto (t,U)).eventually (match_mem_nhds U _ _ (half_pos hε))
  filter_upwards [ht,hU] with z hz hm
  obtain ⟨s,hs,ha⟩ := hm
  rw [dist_comm,dist_eq_norm] at hz
  refine ⟨s+(t-z.1),(norm_add_le _ _).trans_lt (by linarith),?_⟩
  intro i a h
  change (i,a+t) ∈ U.val ↔ (i,a+(s+(t-z.1))+z.1) ∈ z.2.val
  rw [show a+(s+(t-z.1))+z.1 = a+t+s by abel]
  exact ha i (a+t) (norm_add_le_of_le h le_rfl)

instance : ContinuousVAdd Plane Omega := ⟨continuous_nativeTranslation⟩
instance : MeasurableSpace Omega := borel Omega
instance : BorelSpace Omega := ⟨rfl⟩

#print axioms continuous_nativeMap
#print axioms finite_native_window

end Pisot79.Native
