module
public import Resonant.PoleSource.Multiplier

@[expose] public noncomputable section
namespace Corner.PoleSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)
open ShapeSpeed (path)
open PolePath
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Strip (Plane)

def envelope (G : Block v P) (n m : ℕ) (z w : ℝ) (q : Plane) :=
  demodulate n (ShapeFrame.waves G q.1 q.2 n m) z w - (v.φ z : ℂ)

def error (G : Block v P) (ρ h : ℝ) (n m k l : ℕ) : Wave := fun z w =>
  iteratedDeriv k (fun t => iteratedDeriv l (fun u =>
    envelope G n m z w (ρ*Real.exp u,h*Real.exp t)) 0) 0

def Smooth (G : Block v P) (ρ h : ℝ) (n m : ℕ) :=
  ∀ z w, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
    ShapeFrame.waves G p.1 p.2.1 n m p.2.2.1 p.2.2.2) (ρ,h,z,w)

lemma gradient (hs : Smooth G ρ h n m) (z w : ℝ) (τ : Bool) :
    DifferentiableAt ℝ (fun t => envelope G n m z w (path τ (ρ,h) t)) 0 := by
  have hp := (ShapeSpeed.smooth_path τ (ρ,h)).differentiable (by simp) 0
  have he := hp.fst.prodMk (hp.snd.prodMk (differentiableAt_const (z,w)))
  have hd := (hs z w).differentiableAt (by simp)
  have hh := hd
  rw [show (ρ,h,z,w) = ((path τ (ρ,h) 0).1,(path τ (ρ,h) 0).2,z,w) by simp] at hh
  have hu := hh.comp 0 he
  exact (hu.const_mul (phase (-(n*w)))).sub_const _

lemma value {f : Wave} (hf : WaveError f 0 0 (C*h/r)) (hc : 0 < C)
    (hr : h/r ≤ 1) (z w : ℝ) : ‖f z w‖ ≤ C := by
  have ht := hf z w
  rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,mul_div_assoc] at ht
  exact ht.trans (mul_le_of_le_one_right hc.le hr)

lemma controlled (hs : Smooth G ρ h n m)
    (h₀ : WaveError (error G ρ h n m 0 0) 0 0 (A*h/r))
    (h₁ : WaveError (error G ρ h n m 0 1) 0 0 (B*h/r))
    (h₂ : WaveError (error G ρ h n m 1 0) 0 0 (C*h/r))
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hr : h/r ≤ 1) (z w : ℝ) :
    Control (envelope G n m z w) (ρ,h) (A+B+C) := by
  constructor
  · have he := value h₀ ha hr z w
    simp only [error,iteratedDeriv_zero,Real.exp_zero,mul_one] at he
    exact he.trans (by linarith)
  intro τ
  refine ⟨_,(gradient hs z w τ).hasDerivAt,?_⟩
  cases τ
  · have he := value h₁ hb hr z w
    simp only [error,iteratedDeriv_zero,iteratedDeriv_one,Real.exp_zero,mul_one] at he
    exact he.trans (by linarith)
  have he := value h₂ hc hr z w
  simp only [error,iteratedDeriv_zero,iteratedDeriv_one,Real.exp_zero,mul_one] at he
  exact he.trans (by linarith)

end Corner.PoleSource
