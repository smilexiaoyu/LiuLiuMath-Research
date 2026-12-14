import LiuLiuMath.CRC.Cochains

/-!
# Rational letter weights modulo local potential differences

A potential sees a bounded number of letters before and after a cut.
Longer collars are allowed. Equal collars at the two ends of a legal
word force the sum of a coboundary on that word to vanish.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Filter
variable {A : Type*}

def Legal (σ : A → List A) (w : List A) : Prop :=
  ∃ (n : ℕ) (a : A) (u v : List A), blockWord σ n a = u ++ w ++ v

def ProperEnds (σ : A → List A) : Prop :=
  ∃ a b, ∀ i, (∃ u, σ i = a :: u) ∧ (∃ v, σ i = v ++ [b])

def InteriorLetters (σ : A → List A) : Prop := ∀ i, ∃ a b, Legal σ [a,i,b]

def Growing (σ : A → List A) : Prop :=
  ∀ i k, ∀ᶠ n in atTop, k ≤ (blockWord σ n i).length

theorem block_add (σ : A → List A) (m n : ℕ) (i : A) :
    blockWord σ (m+n) i = (blockWord σ m i).flatMap (blockWord σ n) := by
  induction m generalizing i with
  | zero => rw [zero_add,blockWord,List.flatMap_singleton]
  | succ m ih =>
    simp only [Nat.succ_add,blockWord,List.flatMap_assoc]
    rw [funext ih]

theorem Legal.expand {σ : A → List A} {w : List A} (h : Legal σ w) (n : ℕ) :
    Legal σ (w.flatMap (blockWord σ n)) := by
  obtain ⟨m,a,u,v,he⟩ := h
  exact ⟨m+n,a,u.flatMap (blockWord σ n),v.flatMap (blockWord σ n),
    by rw [block_add,he,List.flatMap_append,List.flatMap_append]⟩

abbrev Weight (A : Type*) := (A →₀ ℤ) →ₗ[ℤ] ℚ

def Sees (k : ℕ) (l r : List A) (p : List A × List A) : Prop :=
  k ≤ p.1.length ∧ k ≤ p.2.length ∧ (∃ u, l = u ++ p.1) ∧ (∃ v, r = p.2 ++ v)

lemma Sees.shrink {k m : ℕ} {l r : List A} {p : List A × List A}
    (h : Sees m l r p) (hle : k ≤ m) : Sees k l r p :=
  ⟨hle.trans h.1,hle.trans h.2.1,h.2.2⟩

def boundaries (σ : A → List A) : Submodule ℚ (Weight A) where
  carrier := { f | ∃ (k : ℕ) (B : List A × List A → ℚ),
    ∀ l w r, Legal σ (l ++ w ++ r) → ∀ p q, Sees k l (w ++ r) p → Sees k (l ++ w) r q →
      f (pop w) = B q - B p }
  zero_mem' := ⟨0,fun _ => 0,fun _ _ _ _ _ _ _ _ => (sub_self _).symm⟩
  add_mem' := by
    rintro f g ⟨k,B,hB⟩ ⟨m,C,hC⟩
    refine ⟨max k m,fun x => B x + C x,?_⟩
    intro l w r h p q hp hq
    rw [LinearMap.add_apply, hB _ _ _ h _ _ (hp.shrink (le_max_left ..)) (hq.shrink (le_max_left ..)),
      hC _ _ _ h _ _ (hp.shrink (le_max_right ..)) (hq.shrink (le_max_right ..)),
      add_sub_add_comm]
  smul_mem' := by
    rintro a f ⟨k,B,hB⟩
    refine ⟨k,fun x => a • B x,?_⟩
    intro l w r h p q hp hq
    rw [LinearMap.smul_apply,hB _ _ _ h _ _ hp hq,smul_sub]

abbrev LetterClasses (σ : A → List A) := Weight A ⧸ boundaries σ

lemma common_collar {σ : A → List A} (proper : ProperEnds σ)
    (grow : Growing σ) (k : ℕ) :
    ∀ᶠ n in atTop, ∃ p : List A × List A, ∀ i j,
      Sees k (blockWord σ n i) (blockWord σ n j) p := by
  obtain ⟨a,b,h⟩ := proper
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((grow a k).and (grow b k))
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨ha,hb⟩ := hN n (by omega)
    refine ⟨(blockWord σ n b,blockWord σ n a),fun i j => ⟨hb,ha,?_,?_⟩⟩
    · obtain ⟨u,hu⟩ := (h i).2
      exact ⟨u.flatMap (blockWord σ n),by simp only [blockWord,hu,List.flatMap_append,
        List.flatMap_singleton]⟩
    · obtain ⟨v,hv⟩ := (h j).1
      exact ⟨v.flatMap (blockWord σ n),by simp only [blockWord,hv,List.flatMap_cons]⟩

theorem vanishing_on_blocks {σ : A → List A} (proper : ProperEnds σ)
    (grow : Growing σ) (interior : InteriorLetters σ)
    (f : Weight A) (hf : (boundaries σ).mkQ f = 0) :
    ∀ᶠ n in atTop, ∀ x, f (incidence (blockWord σ n) x) = 0 := by
  obtain ⟨k,B,hB⟩ := (Submodule.Quotient.mk_eq_zero (boundaries σ)).mp hf
  filter_upwards [common_collar proper grow k] with n hn
  obtain ⟨p,hp⟩ := hn
  have hw (i : A) : f (pop (blockWord σ n i)) = 0 := by
    obtain ⟨a,b,hab⟩ := interior i
    have hl := hab.expand n
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,← List.append_assoc] at hl
    have h₁ := hp a i
    have h₂ := hp i b
    obtain ⟨v,hv⟩ := h₁.2.2.2
    obtain ⟨u,hu⟩ := h₂.2.2.1
    have hl' : Sees k (blockWord σ n a) (blockWord σ n i ++ blockWord σ n b) p :=
      ⟨h₁.1,h₁.2.1,h₁.2.2.1,v ++ blockWord σ n b,by rw [hv,List.append_assoc]⟩
    have hr' : Sees k (blockWord σ n a ++ blockWord σ n i) (blockWord σ n b) p :=
      ⟨h₂.1,h₂.2.1,⟨blockWord σ n a ++ u,by rw [hu,List.append_assoc]⟩,h₂.2.2.2⟩
    exact (hB _ _ _ hl p p hl' hr').trans (sub_self _)
  have he : f.comp (incidence (blockWord σ n)) = 0 := by
    apply Finsupp.lhom_ext
    intro i a
    rw [LinearMap.comp_apply,incidence_single,map_zsmul,hw,smul_zero]
    rfl
  exact fun x => LinearMap.congr_fun he x

end LiuLiuMath.CRC
