module
public import Resonant.Reference.Divide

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


def axis (i : Fin N) : E N := EuclideanSpace.single i 1

def slow (Y : E N → Line) := ∑ i : Fin N, pd (pd Y (axis i)) (axis i)

def mixed (ρ : Field N) (Y : E N → Line) := ∑ i : Fin N,
  (coeff (df (df ρ (axis i)) (axis i)) * rd Y 1 +
    coeff (fun x => 2 * df ρ (axis i) x) * pd (rd Y 1) (axis i))

lemma both_sum {ι : Type} {s : Finset ι} {g : ι → E N → Line} (ho : IsOpen O)
    (h : ∀ i ∈ s, Both O m (g i)) : Both O m (∑ i ∈ s, g i) :=
  fun _ hσ => NormalODE.Symbol.sum ho fun i hi => h i hi _ hσ

lemma both_const (hp : Smooth O p) : Both O 0 (coeff p) := by
  intro σ _ j
  cases j with
  | zero => rw [rd_zero]; exact coefficient hp
  | succ j =>
    rw [show rd (coeff p) (j+1) = 0 by
      ext x t
      rw [rd,iteratedDeriv_succ',show deriv (coeff p x) = 0 from funext fun _ => deriv_const _ _]
      simp]
    exact NormalODE.zero _ _ _

lemma slow_bound (ho : IsOpen O) (hy : Both O m Y) : Both O m (slow Y) :=
  both_sum ho fun _ _ => (hy.dir ho _).dir ho _

lemma mixed_bound (ho : IsOpen O) (hr : Smooth O ρ) (hy : Both O m Y) :
    Both O (m-1) (mixed ρ Y) := by
  apply both_sum ho
  intro i _
  have h : NormalODE.SmoothOn O (df ρ (axis i)) := NormalODE.SmoothOn.dir hr _
  exact ((hy.line 1).by_coeff (h.dir _) ho).plus
    (((hy.line 1).dir ho _).by_coeff (fun _ hx => contDiffAt_const.mul (h _ hx)) ho) ho

lemma ends (hv : Calibrated v) (hs : Split O S) (hp : Positive O p)
    (hpq : ∀ x ∈ O, p x^3 = q x) : LinearEnds O q (branch v S p) := by
  intro σ hσ m
  have hV (V : Line) (hV : Matched V) :=
    hp.ends hs.op hV.smooth (hv.laws.2.2.2.1 _ hV).2.2.2 hpq σ hσ m
  apply NormalODE.Symbol.localize
  intro x hx
  by_cases h : x ∈ S
  · refine ⟨_,hs.yes,⟨hx,h⟩,((hV _ hv.lower).restrict inter_subset_left).congr hs.yes ?_⟩
    intro z hz
    simp only [Pi.sub_apply,branch,ite_eq_left hz.2]; rfl
  refine ⟨_,hs.no,⟨hx,h⟩,((hV _ hv.upper).restrict sdiff_subset).congr hs.no ?_⟩
  intro z hz
  simp only [Pi.sub_apply,branch,ite_eq_right hz.2]; rfl

lemma lead_equation (hv : Calibrated v) (S : Set (E N)) (hpq : p x^3 = q x) (s : ℝ) :
    -rd (branch v S p) 2 x s + (branch v S p x s)^2 = (q x*s)^2 := by
  let V := if x ∈ S then v.lower else v.upper
  have hm : Matched V := by unfold V; split; exact hv.lower; exact hv.upper
  change -iteratedDeriv 2 (fun u => p x^2 * V (p x*u)) s + (p x^2 * V (p x*s))^2 = _
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hm.1,← hpq]
  linear_combination (p x)^4 * hm.2.1 (p x*s)

end Corner.RefBuild
