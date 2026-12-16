import RauzyN4.RecursiveExtensorPlans

/-! The fixed extension family is entirely original-carrier valued. No
ambient initial extension is used as an original fill: closedness and the
full H-tail estimate prove carrier membership at every source point. This
produces true all-normal-source absolute extension, not just sphere filling. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.RecursiveExtensor
universe u v
set_option maxHeartbeats 6000000
variable {S : Type v} (D : Family S) {B : ℝ}
variable (Q : ∀ p : Problem.{u,v} D,Plan D B p)

theorem fixed_branch (p : Problem.{u,v} D) (x : p.Source) :
    ∃ (i : Slot) (y : ((Q p).child i).Source),
      branchAffine ((Q p).shift i) '' D.K ((Q p).child i).state ⊆ D.K p.state ∧
      (fixed D Q).val ⟨p,x⟩=branchAffine ((Q p).shift i) ((fixed D Q).val ⟨(Q p).child i,y⟩) := by
  obtain ⟨i,hi⟩ := (Q p).exists_piece x
  refine ⟨i,(Q p).coordinate i ⟨x,hi⟩,(Q p).subset i ⟨x,hi⟩,?_⟩
  have he := congrArg (fun F : Space.{u,v} D => F.val ⟨p,x⟩) (fixed_one_step D Q)
  change (Q p).assembled (fixed D Q) x=(fixed D Q).val ⟨p,x⟩ at he
  exact he.symm.trans ((Q p).assembled_on (fixed D Q) i ⟨x,hi⟩)

theorem fixed_approximates (n : ℕ) (p : Problem.{u,v} D) (x : p.Source) :
    ∃ y∈D.K p.state,∃ z∈stablePlane,
      ‖z‖≤‖(fixed D Q).val‖+D.bound ∧
      (fixed D Q).val ⟨p,x⟩-y=(H^[n]) z := by
  induction n generalizing p x with
  | zero =>
    obtain ⟨y,hy⟩ := D.nonempty p.state
    refine ⟨y,hy,(fixed D Q).val ⟨p,x⟩-y,
      stable_difference ((fixed D Q).property.2 _) (D.plane _ hy),?_,rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (family_norm_bound D _ _) (D.norm_le _ _ hy))
  | succ n ih =>
    obtain ⟨i,u,hi,he⟩ := fixed_branch D Q p x
    obtain ⟨y,hy,z,hz,hbound,hu⟩ := ih ((Q p).child i) u
    refine ⟨branchAffine ((Q p).shift i) y,hi ⟨y,hy,rfl⟩,z,hz,hbound,?_⟩
    rw [he,branchAffine_difference,hu,Function.iterate_succ_apply']

theorem fixed_mem (p : Problem.{u,v} D) (x : p.Source) :
    (fixed D Q).val ⟨p,x⟩∈D.K p.state := by
  apply (D.compact p.state).isClosed.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (1/9:ℝ)^n*(‖(fixed D Q).val‖+D.bound)) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9:ℝ)|<1)
    simpa using hp.mul_const (‖(fixed D Q).val‖+D.bound)
  obtain ⟨n,hn⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨y,hy,z,hz,hbound,he⟩ := fixed_approximates D Q (16*n) p x
  refine ⟨y,hy,?_⟩
  rw [dist_eq_norm,he]
  exact lt_of_le_of_lt ((H_block_norm n hz).trans
    (mul_le_mul_of_nonneg_left hbound (by positivity))) hn

include Q
/-- Full absolute extension for every closed subset of every normal source
of universe u. The supplied plans are finite original boundary-anchored
assemblies, not pre-existing original-valued extensions. -/
theorem family_tietze (s : S) : TietzeExtension.{u,0} (D.K s) where
  exists_restrict_eq' A hA f := by
    let p : Problem.{u,v} D := {
      state := s
      Source := _
      topology := inferInstance
      normal := inferInstance
      A := A
      closed := hA
      boundary := ⟨fun a => (f a).val,continuous_subtype_val.comp f.continuous⟩
      boundary_mem := fun a => (f a).property }
    let F : C(p.Source,D.K s) := {
      toFun x := ⟨(fixed D Q).val ⟨p,x⟩,fixed_mem D Q p x⟩
      continuous_toFun := (component D (fixed D Q) p).continuous.subtype_mk _ }
    refine ⟨F,?_⟩
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    exact (fixed D Q).property.1 p a

omit Q

/-- The atlas hypotheses concern only exact finite covers, proper
intersections and strict affine children. No member is assumed an extensor. -/
theorem Atlas.family_tietze (T : Atlas.{u,v} D) (s : S) : TietzeExtension.{u,0} (D.K s) :=
  RecursiveExtensor.family_tietze D T.plan s

end RauzyN4.RecursiveExtensor
