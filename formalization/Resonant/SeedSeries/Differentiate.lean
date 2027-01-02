module
public import Resonant.SeedSeries.Linearity

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}

structure Patch (O : Set (E N)) : Prop where
  isOpen : IsOpen O
  inner : O ⊆ (shell N).Ω
  symm : ∀ g : E N ≃ₗᵢ[ℝ] E N, MapsTo g O O
  center : sphere N ⊆ O

lemma Patch.ne (ho : Patch O) (hx : x ∈ O) : x ≠ 0 :=
  closed_ne (subset_closure (ho.inner hx))

lemma Patch.signed (ho : Patch O) : Smooth O rho :=
  fun _ hx => rho_smooth (ho.ne hx)

lemma Patch.curv (ho : Patch O) : Smooth O curvature :=
  fun _ hx => curv_smooth (ho.ne hx)

lemma slow_zero (O : Set (E N)) : EqOn (RefBuild.slow 0) 0 O := by
  intro x hx
  ext s
  rw [slow_eq (O := O) (Y := 0) (fun _ _ _ => contDiffAt_const) hx]
  simp only [Pi.zero_apply,Lap,InnerProductSpace.laplacian_const]

lemma mixed_zero (ho : Patch O) : EqOn (RefBuild.mixed rho 0) 0 O := by
  intro x hx
  have ht := spatial_mix (ho.ne hx) (p := (0 : Field N)) contDiffAt_const (0 : Line)
  rw [show tensor (0 : Field N) (0 : Line) = 0 by ext; simp [tensor]] at ht
  simpa [tensor] using ht

lemma Span.slow (hy : Span O S Y) (ho : Patch O)
    (ht : ∀ p f, Smooth O p → S p → Admissible f → Span O T (tensor (Lap p) f)) :
    Span O T (RefBuild.slow Y) := by
  induction hy with
  | zero => exact Span.zero.congr (slow_zero O)
  | atom hp hs hf =>
    exact (ht _ _ hp hs hf).congr fun _ hx => spatial_lap (hp _ hx) _
  | add h₁ h₂ i₁ i₂ =>
    exact (i₁.add i₂).congr (slow_linear (h₁.reg ho.isOpen) (h₂.reg ho.isOpen))
  | congr h₁ he i =>
    have hr := h₁.reg ho.isOpen
    exact i.congr (slow_agree ho.isOpen (hr.congr ho.isOpen he) hr he)

lemma Span.mixed (hy : Span O S Y) (ho : Patch O)
    (ht : ∀ p f, Smooth O p → S p → Admissible f → Span O T (tensor (mix p) f)) :
    Span O T (RefBuild.mixed rho Y) := by
  induction hy with
  | zero => exact Span.zero.congr (mixed_zero ho)
  | atom hp hs hf =>
    exact (ht _ _ hp hs hf.der).congr fun _ hx => spatial_mix (ho.ne hx) (hp _ hx) _
  | add h₁ h₂ i₁ i₂ =>
    exact (i₁.add i₂).congr
      (mixed_linear ho.isOpen ho.signed (h₁.reg ho.isOpen) (h₂.reg ho.isOpen))
  | congr h₁ he i =>
    exact i.congr (mixed_agree ho.isOpen ho.signed ho.signed (fun _ _ => rfl) he)

end Corner.SeedSeries
