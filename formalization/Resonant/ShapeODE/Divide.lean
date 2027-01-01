module
public import Resonant.ShapeAngle.Frame
public import Resonant.Reference.Recursion

@[expose] public noncomputable section
namespace Corner.ShapeODE
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}

open RefBuild

lemma remainder (ho : IsOpen O) (hq : Positive O b₁) (hu : LinearEnds O b₁ J)
    (hh : Both O m₀ H) : Both O (m₀-3) (H - act J (RefBuild.quotient b₁ H)) := by
  let Y := RefBuild.quotient b₁ H
  have hy : Both O (m₀-1) Y := quotient_bound ho hq hh
  intro σ hσ
  have h₁ := ((hu σ hσ (-2)).mul (hy σ hσ) ho).by_coeff
    (p := fun _ => (2:ℝ)) (fun _ _ => contDiffAt_const) ho
  rw [show -2 + (m₀-1) = m₀-3 by ring] at h₁
  have h₂ : Symbol O σ (m₀-3) (rd Y 2) := (hy.line 2 σ hσ).mono (by omega)
  apply (h₂.minus h₁ ho).agree ho hσ
    (hh.reg.sub (reg_act (hu.symbol hq ho).reg hy.reg))
  filter_upwards [eventually_gt_atTop (2:ℝ)] with t ht x hx
  have ht' : 0 < t := by linarith
  have he : 2*model b₁ σ x (σ*t)*Y x (σ*t) = H x (σ*t) := by
    simp only [model,coeff,Pi.mul_apply,Y,RefBuild.quotient,invTail_eq hσ ht,
      cap,Side.twice hσ,step_high _ ht.le,zpow_one]
    have hq' := hq.2 x hx
    field_simp
  change iteratedDeriv 2 (Y x) (σ*t) - 2*((J x (σ*t)-model b₁ σ x (σ*t))*Y x (σ*t)) =
    H x (σ*t) - (-iteratedDeriv 2 (Y x) (σ*t)+2*J x (σ*t)*Y x (σ*t))
  linarith only [he]

variable [FiniteDimensional ℝ X]

lemma solve (hV : Matched V) (hn : RegularShift V 0) (ho : IsOpen O)
    (hp : Positive O b₀) (hq : Positive O b₁) (hpq : ∀ x ∈ O, b₀ x^3 = b₁ x)
    (j : ℕ) (hh : Both O j H) :
    ∃ Y, Both O ((j:ℤ)-1) Y ∧ ∀ x ∈ O, act (potential V b₀) Y x = H x := by
  induction j generalizing H with
  | zero => exact solve_bounded hV hn ho hp hq hpq hh (by simp) (by simp)
  | succ j ih =>
    have ht := hp.ends ho hV.smooth (Decay.correction_tail hV.transfer hV.even) hpq
    have hr := remainder ho hq ht hh
    obtain ⟨Y,hy,he⟩ := ih (hr.mono (by omega))
    have hx := quotient_bound ho hq hh
    refine ⟨RefBuild.quotient b₁ H + Y,hx.plus (hy.mono (by omega)) ho,fun x hm => ?_⟩
    rw [act_sum hx.reg hy.reg _ hm,Pi.add_apply,he x hm,Pi.sub_apply,add_sub_cancel]

end Corner.ShapeODE
