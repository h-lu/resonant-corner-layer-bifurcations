module
public import Resonant.ShellRadial.Average

@[expose] public noncomputable section
namespace Corner.ShellRadial
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}

def coeff (p ψ : Field N) : Line := fun r => Angular.br p (fun y => ψ (r • y))

lemma coeff_reg (hN : 2 ≤ N) (hp : Solid l p) (hψ : ClassicalField (shell N) ψ) :
    Profile (coeff p ψ) := by
  let K : ℝ × E N → ℝ := fun z => p z.2 * ψ (z.1 • z.2)
  have hk : ∀ r ∈ band, ∀ y ∈ sphere N, ContDiffAt ℝ 2 K (r,y) := by
    intro r hr y hy
    exact ((hp.reg.contDiffAt.of_le (by simp)).comp (r,y) contDiffAt_snd).mul
      ((hψ.1 _ (scale_closed hy hr)).comp (r,y) (contDiffAt_fst.smul contDiffAt_snd))
  have he : ∀ r : ℝ, r = 1/2 ∨ r = 3/2 → deriv (coeff p ψ) r = 0 := by
    intro r hr
    have hb : r ∈ band := by rcases hr with rfl|rfl <;> norm_num [band]
    apply average_deriv_zero (K := K) hN (fun y hy => (hk r hb y hy).of_le (by decide))
    intro y hy
    have ht := (hψ.1 _ (scale_closed hy hb)).differentiableAt (by decide)
    have h := ht.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).smul_const y)
    have h' : HasDerivAt (fun s : ℝ => ψ (s • y)) 0 r := by
      simpa only [Function.comp_def,one_smul,endpoint_deriv hψ hy hr] using h
    simpa only [K,mul_zero] using h'.const_mul (p y)
  exact ⟨fun r hr => average_smooth (K := K) (j := 2) hN (hk r hr),
    he _ (.inl rfl),he _ (.inr rfl)⟩

lemma coeff_lift (hr : r ∈ band) (p q : Field N) (f : Line) :
    coeff p (angularLift f q) r = f r * Angular.br p q := by
  rw [coeff,← Angular.br_smul']
  rw [Angular.br_comm,Angular.br_comm p]
  apply Angular.br_congr
  intro y hy
  exact lift_scale hy hr _ _

lemma coeff_zero (hN : 3 ≤ N) (B : ∀ l, Homogeneous.Frame N l)
    (hc : ContinuousOn ψ (shell N).closed)
    (hz : ∀ l i, ∀ r ∈ band, coeff ((B l).vec i) ψ r = 0) :
    Same (shell N) ψ 0 := by
  intro x hx
  have hc' : ContinuousOn (fun y => ψ (‖x‖ • y)) (sphere N) :=
    hc.comp (show ContinuousOn (fun y : E N => ‖x‖ • y) (sphere N) from by fun_prop) (fun _ hy => scale_closed hy (closed_bounds hx))
  have h := Homogeneous.frame_complete hN B hc'
    (fun l i => hz l i _ (closed_bounds hx)) _ (direction_mem (closed_ne hx))
  rw [radial (closed_ne hx)] at h
  exact h


end Corner.ShellRadial
