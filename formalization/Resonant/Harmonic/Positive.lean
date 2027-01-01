module
public import Resonant.Harmonic.Fixed
public import Resonant.Zoom.Translate

@[expose] public noncomputable section
namespace Corner.Harmonic
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}
open Flatten
variable {m j₀ : ℕ} {w v₀ e₀ : E N} {F₀ G₀ : Field N}

open ShellPolar
lemma homogeneous_positive (hN : 2 ≤ N) (hc : Continuous p)
    (he : ∀ t : ℝ, 0 < t → ∀ x, p (t • x) = t^l * p x)
    (hp : ∀ x, 0 ≤ p x) (hx : x ∈ sphere N) (hpos : 0 < p x) :
    0 < avg p := by
  have hs : IntegrableOn p (shell N).Ω :=
    (hc.continuousOn.integrableOn_compact (geometry hN).compact).mono_set subset_closure
  have ht : 0 < ∫ x in (shell N).Ω, p x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hp) hs]
    exact (hc.isOpen_support.inter shell_open).measure_pos volume ⟨x,hpos.ne',inside hx⟩
  have hr : 0 < radialInt N (fun r => r^l) := radial_pos (continuousOn_id.pow _)
    (fun t ht => pow_pos (show 0 < t by linarith [ht.1]) l) _
  rw [separate hN hc.continuousOn (fun r => r^l) p (fun y _ t ht =>
    he (1+t) (by linarith [ht.1]) y)] at ht
  exact pos_of_mul_pos_right ht hr.le

lemma Solid.identify (hp : Solid l p) (hN : 2 ≤ N) (h₀ : ∀ x ∈ sphere N, p x = 0) : p = 0 := by
  have h : ∀ x ≠ (0:E N), p x = 0 := by
    intro x hx
    rw [(hp.decompose hx).eq_of_nhds,angle,h₀ _ (direction_mem hx),mul_zero]
  funext x
  by_cases hx : x = 0
  · subst x
    cases l with
    | zero =>
      obtain ⟨y,hy⟩ := (unit_connected hN).nonempty
      exact (hp.constant (y := y)).trans (h₀ _ hy)
    | succ l => simpa using hp.scale 0 (0:E N)
  exact h x hx

lemma Solid.square_pos (hp : Solid l p) (hN : 2 ≤ N) (hx : x ∈ sphere N) (hn : p x ≠ 0) :
    0 < avg (p*p) := by
  apply homogeneous_positive (l := l+l) hN (hp.reg.continuous.mul hp.reg.continuous)
    _ (fun y => mul_self_nonneg _) hx (mul_self_pos.mpr hn)
  intro t _ y
  simp only [Pi.mul_apply,hp.scale,pow_add]
  ring

end Corner.Harmonic
