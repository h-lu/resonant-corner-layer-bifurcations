module
public import Resonant.Reference.Region

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}
variable {A B D : ℝ} {l : ℕ} {F G : ℕ → Family N} {θ : Line}

def Regular (K : Set (E N)) (h : ℝ) (f : Family N) :=
  ∀ x ∈ K, ContDiffAt ℝ ∞ (joint f) (h,x)

def SameJet (K : Set (E N)) (h : ℝ) (f g : Family N) :=
  ∀ x ∈ K, joint f =ᶠ[𝓝 (h,x)] joint g

def FiniteJet (K : Set (E N)) (h : ℝ) : ℕ → ℝ → Family N → Prop
  | 0, C, f => Regular K h f ∧ ∀ x ∈ K, |f h x| ≤ C
  | n+1, C, f => FiniteJet K h n C f ∧ ∀ o, FiniteJet K h n C (actD o f)

lemma SameJet.act (he : SameJet K h f g) (o : Option (Fin N)) :
    SameJet K h (actD o f) (actD o g) :=
  fun _ hx => (he _ hx).eventuallyEq_nhds.mono fun z hz => act_congr (h := z.1) (x := z.2) hz o

lemma SameJet.of_param (he : f =ᶠ[𝓝 h] g) : SameJet K h f g :=
  fun x _ => ((continuousAt_fst : ContinuousAt Prod.fst (h,x)).eventually he).mono fun _ hz =>
    congrFun hz _

lemma FiniteJet.reg (hj : FiniteJet K h k C f) : Regular K h f := by
  induction k with
  | zero => exact hj.1
  | succ k ih => exact ih hj.1

lemma FiniteJet.mono (hj : FiniteJet K h k C f) (hC : C ≤ A) : FiniteJet K h k A f := by
  induction k generalizing f with
  | zero => exact ⟨hj.1,fun x hx => (hj.2 x hx).trans hC⟩
  | succ k ih => exact ⟨ih hj.1,fun o => ih (hj.2 o)⟩

lemma FiniteJet.down (hj : FiniteJet K h k C f) (hi : i ≤ k) : FiniteJet K h i C f := by
  induction hi with
  | refl => exact hj
  | step _ ih => exact ih hj.1

lemma FiniteJet.congr (hj : FiniteJet K h k C f) (he : SameJet K h f g) :
    FiniteJet K h k C g := by
  induction k generalizing f g with
  | zero =>
    exact ⟨fun _ hx => (hj.1 _ hx).congr_of_eventuallyEq (he _ hx).symm,fun _ hx =>
      (congrArg abs (he _ hx).eq_of_nhds.symm).trans_le (hj.2 _ hx)⟩
  | succ k ih => exact ⟨ih hj.1 he,fun o => ih (hj.2 o) (he.act o)⟩

lemma jet_zero (K : Set (E N)) (h : ℝ) (k : ℕ) : FiniteJet K h k 0 0 := by
  induction k with
  | zero => exact ⟨fun _ _ => contDiffAt_const,fun _ _ => by simp⟩
  | succ k ih =>
    refine ⟨ih,fun o => ?_⟩
    rw [show actD o (0 : Family N) = 0 by cases o <;> ext <;> simp [actD,df]]
    exact ih

lemma FiniteJet.add (hf : FiniteJet K h k A f) (hg : FiniteJet K h k B g) :
    FiniteJet K h k (A+B) (f+g) := by
  induction k generalizing f g with
  | zero => exact ⟨fun _ hx => (hf.1 _ hx).add (hg.1 _ hx),
      fun _ hx => (abs_add_le ..).trans (add_le_add (hf.2 _ hx) (hg.2 _ hx))⟩
  | succ k ih =>
    refine ⟨ih hf.1 hg.1,fun o => (ih (hf.2 o) (hg.2 o)).congr ?_⟩
    intro x hx
    filter_upwards [nearby_diff (hf.reg _ hx),nearby_diff (hg.reg _ hx)] with ⟨t,y⟩ hf hg
    symm
    cases o with
    | none =>
      exact (congrArg (t * ·) ((d_h hf).hasDerivAt.add (d_h hg).hasDerivAt).deriv).trans (mul_add ..)
    | some i => exact DFunLike.congr_fun ((d_x hf).hasFDerivAt.add (d_x hg).hasFDerivAt).fderiv _

lemma FiniteJet.mul (hf : FiniteJet K h k A f) (hg : FiniteJet K h k B g)
    (ha : 0 ≤ A) (hb : 0 ≤ B) : FiniteJet K h k (2^k*A*B) (f*g) := by
  induction k generalizing f g with
  | zero =>
    refine ⟨fun _ hx => (hf.1 _ hx).mul (hg.1 _ hx),fun x hx => ?_⟩
    rw [pow_zero,one_mul,Pi.mul_apply,Pi.mul_apply,abs_mul]
    exact mul_le_mul (hf.2 _ hx) (hg.2 _ hx) (abs_nonneg _) ha
  | succ k ih =>
    refine ⟨(ih hf.1 hg.1).mono (by rw [pow_succ]; nlinarith [show 0 ≤ 2^k*A*B by positivity]),
      fun o => ?_⟩
    have hh := (ih (hf.2 o) hg.1).add (ih hf.1 (hg.2 o))
    rw [show 2^(k+1)*A*B = 2^k*A*B+2^k*A*B by ring]
    apply hh.congr
    intro x hx
    filter_upwards [nearby_diff (hf.reg _ hx),nearby_diff (hg.reg _ hx)] with ⟨t,y⟩ hf hg
    symm
    cases o with
    | none =>
      refine (congrArg (t * ·) ((d_h hf).hasDerivAt.mul (d_h hg).hasDerivAt).deriv).trans ?_
      simp [joint,actD]
      ring
    | some i =>
      refine (DFunLike.congr_fun ((d_x hf).hasFDerivAt.mul (d_x hg).hasFDerivAt).fderiv (axis i)).trans ?_
      simp [joint,actD,df]
      ring


lemma jet_stage (hc : 0 < C) (hl : 0 ≤ L)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), FiniteJet K h k (C*h^a) f) : Stage K L k a f := by
  induction k generalizing f with
  | zero => exact ⟨he.mono fun _ ht => ht.1,C,hc,he.mono fun _ ht => ht.2⟩
  | succ k ih =>
    refine ⟨ih (he.mono fun _ ht => ht.1),fun o =>
      (ih (he.mono fun _ ht => ht.2 o)).lower (sub_le_self _ ?_) le_rfl⟩
    cases o
    · exact le_rfl
    · exact hl

lemma Size.shrink (hf : Size K a f) (ha : b < a) (hc : 0 < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, |f h x| ≤ C * h^b := by
  obtain ⟨B,hB,hf⟩ := hf
  filter_upwards [hf,small,(small_rpow (sub_pos.mpr ha)).eventually
    (gt_mem_nhds (div_pos hc hB))] with h ht hh he x hx
  have hb : B*h^(a-b) ≤ C := (lt_div_iff₀' hB).mp he |>.le
  exact (ht _ hx).trans (by
    convert mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hh.1.le b) using 1
    rw [mul_assoc,← Real.rpow_add hh.1,sub_add_cancel])

lemma Est.jet (hf : Est K L a f) (hl : 0 ≤ L) (hk : b + k*L < a) (hc : 0 < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), FiniteJet K h k (C*h^b) f := by
  induction k generalizing f a with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hk
    exact hf.smooth.and (hf.size.shrink hk hc)
  | succ k ih =>
    push_cast at hk
    have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ o, FiniteJet K h k (C*h^b) (actD o f) := by
      rw [eventually_all]
      intro o
      refine ih (hf.act o) ?_
      cases o <;> rw [cost] <;> linarith
    exact (ih hf (by linarith)).and ht

end Corner.RefBuild
