import RauzyN4.RecursiveFillingSpace

/-! Simultaneous continuous square fillings for an ARBITRARY discrete set of
loop indices. Uniform boundedness, not finiteness of the index set, supplies
a complete sup-metric space. Initial cones are only ambient, not carrier disks. -/
noncomputable section
open Set Filter Topology
open scoped BoundedContinuousFunction
namespace RauzyN4.AllLoopFill
set_option maxHeartbeats 4000000
abbrev I := unitInterval
abbrev Square := I × I
variable {S : Type*} [TopologicalSpace S] [DiscreteTopology S]

structure BoundaryData (S : Type*) where
  base : S → R4
  base_plane : ∀ s,base s ∈ stablePlane
  loop : ∀ s,Path (base s) (base s)
  loop_plane : ∀ s t,loop s t ∈ stablePlane
  bound : ℝ
  bound_nonneg : 0≤bound
  loop_bound : ∀ s t,‖loop s t‖ ≤ bound

variable (D : BoundaryData S)
abbrev Functions := S →ᵇ C(Square,R4)

def Conditions (F : Functions (S := S)) : Prop :=
  (∀ s t,F s (0,t)=D.loop s t ∧ F s (1,t)=D.base s ∧
    F s (t,0)=D.base s ∧ F s (t,1)=D.base s) ∧ ∀ s x,F s x ∈ stablePlane
abbrev Space := {F : Functions (S := S) // Conditions D F}

theorem conditions_closed : IsClosed {F : Functions (S := S) | Conditions D F} := by
  have ev (s : S) (x : Square) : Continuous (fun F : Functions (S := S) => F s x) :=
    (ContinuousEvalConst.continuous_eval_const x).comp (ContinuousEvalConst.continuous_eval_const s)
  have h0 (s : S) (t : I) := isClosed_eq (ev s (0,t))
    (continuous_const : Continuous (fun _ : Functions (S := S) => D.loop s t))
  have hc (s : S) (x : Square) := isClosed_eq (ev s x)
    (continuous_const : Continuous (fun _ : Functions (S := S) => D.base s))
  have hp (s : S) (x : Square) := stablePlane_isClosed.preimage (ev s x)
  convert (isClosed_iInter (fun s => isClosed_iInter (fun t =>
    (h0 s t).inter ((hc s (1,t)).inter ((hc s (t,0)).inter (hc s (t,1))))))).inter
    (isClosed_iInter (fun s => isClosed_iInter (fun x => hp s x))) using 1
  ext F
  simp only [Conditions,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq,Set.mem_preimage]

instance : CompleteSpace (Space D) := (conditions_closed D).completeSpace_coe

theorem base_bound (s : S) : ‖D.base s‖ ≤ D.bound := by simpa only [Path.source] using D.loop_bound s 0

def cone (s : S) : C(Square,R4) := ⟨fun x =>
    (1-(x.1:ℝ)) • D.loop s x.2+(x.1:ℝ) • D.base s,by
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((D.loop s).continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)⟩

theorem cone_bound (s : S) : ‖cone D s‖ ≤ D.bound := by
  apply (ContinuousMap.norm_le (cone D s) D.bound_nonneg).mpr
  intro x
  have ha : 0≤1-(x.1:ℝ) := sub_nonneg.mpr x.1.property.2
  have hb := x.1.property.1
  change ‖(1-(x.1:ℝ)) • D.loop s x.2+(x.1:ℝ) • D.base s‖ ≤ D.bound
  calc
    _ ≤ ‖(1-(x.1:ℝ)) • D.loop s x.2‖+‖(x.1:ℝ) • D.base s‖ := norm_add_le _ _
    _ = (1-(x.1:ℝ))*‖D.loop s x.2‖+(x.1:ℝ)*‖D.base s‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ (1-(x.1:ℝ))*D.bound+(x.1:ℝ)*D.bound :=
      add_le_add (mul_le_mul_of_nonneg_left (D.loop_bound _ _) ha)
        (mul_le_mul_of_nonneg_left (base_bound D s) hb)
    _ = D.bound := by ring

def ambientCone : Space D := by
  let F : Functions (S := S) := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (cone D) D.bound (cone_bound D)
  refine ⟨F,?_,?_⟩
  · intro s t
    change (cone D s) (0,t)=_ ∧ (cone D s) (1,t)=_ ∧ (cone D s) (t,0)=_ ∧ (cone D s) (t,1)=_
    dsimp [cone]
    constructor
    · simp
    constructor
    · simp
    constructor <;> simp only [Path.source,Path.target] <;> rw [← add_smul] <;> simp
  · intro s x
    change total ((1-(x.1:ℝ)) • D.loop s x.2+(x.1:ℝ) • D.base s)=0
    rw [total_add,total_smul,total_smul,D.loop_plane,D.base_plane]
    ring

instance : Nonempty (Space D) := ⟨ambientCone D⟩

def asHomotopy (F : Space D) (s : S) : (D.loop s).Homotopy (Path.refl (D.base s)) where
  toContinuousMap := F.val s
  map_zero_left := fun t => (F.property.1 s t).1
  map_one_left := fun t => (F.property.1 s t).2.1
  prop' t x hx := by
    rcases hx with hx|hx
    · subst x
      change F.val s (t,0)=D.loop s 0
      rw [Path.source]
      exact (F.property.1 s t).2.2.1
    · have h : x=1 := hx
      subst x
      change F.val s (t,1)=D.loop s 1
      rw [Path.target]
      exact (F.property.1 s t).2.2.2

structure Operator (D : BoundaryData S) where
  apply : Space D → Space D
  difference : ∀ F G s x,(apply F).val s x-(apply G).val s x=0 ∨
    ∃ t y,(apply F).val s x-(apply G).val s x=H (F.val t y-G.val t y)

variable (T : Operator D)

theorem iterate_difference (n : ℕ) (F G : Space D) (s : S) (x : Square) :
    ∃ z ∈ stablePlane,‖z‖ ≤ dist F G ∧
      ((T.apply)^[n] F).val s x-((T.apply)^[n] G).val s x=(H^[n]) z := by
  induction n generalizing s x with
  | zero =>
    refine ⟨F.val s x-G.val s x,stable_difference (F.property.2 s x) (G.property.2 s x),?_,rfl⟩
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist x).trans (BoundedContinuousFunction.dist_coe_le_dist s)
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rcases T.difference ((T.apply)^[n] F) ((T.apply)^[n] G) s x with hz|⟨t,y,he⟩
    · refine ⟨0,?_,by simpa using (dist_nonneg : 0 ≤ dist F G),?_⟩
      · change total (0:R4)=0
        simp [total]
      · rw [hz]
        simpa only [Hn_apply] using ((Hn (n+1)).map_zero).symm
    · obtain ⟨z,hz,hb,hstep⟩ := ih t y
      exact ⟨z,hz,hb,by rw [he,hstep,Function.iterate_succ_apply']⟩

theorem iterate16_contracting : ContractingWith (1/9 : NNReal) (T.apply^[16]) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro F G
  change dist ((T.apply)^[16] F).val ((T.apply)^[16] G).val ≤ (1/9:ℝ)*dist F.val G.val
  apply (BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro s
  apply (ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro x
  obtain ⟨z,hz,hb,he⟩ := iterate_difference D T 16 F G s x
  rw [dist_eq_norm,he]
  exact (H_sixteen_norm hz).trans (mul_le_mul_of_nonneg_left hb (by norm_num))

def fixed : Space D := ContractingWith.fixedPoint (T.apply^[16]) (iterate16_contracting D T)

theorem fixed_one_step : T.apply (fixed D T)=fixed D T := by
  have h16 : (T.apply^[16]) (fixed D T)=fixed D T := (iterate16_contracting D T).fixedPoint_isFixedPt
  apply (iterate16_contracting D T).fixedPoint_unique
  change (T.apply^[16]) (T.apply (fixed D T))=T.apply (fixed D T)
  rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',h16]

end RauzyN4.AllLoopFill
