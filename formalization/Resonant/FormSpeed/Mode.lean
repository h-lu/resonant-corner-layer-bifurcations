module
public import Resonant.FormSpeed.Identity

@[expose] public noncomputable section
namespace Corner.FormSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}

open Rayleigh Doublet
open scoped BoundedContinuousFunction
variable {F G : ℝ → Strip.Field} {g f : Wave} {Y Y₁ Y₂ : H} {d z x : ℝ}
  {p₁ : Ripple.Window v M} {X₀ : ℂ × ℂ}
open Band Shear Asymptotics
variable {q : Band.Point} {W : Strip.Field} {u₀ : Point → ℝ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}


def FormBound (v : Normal) (M : Cylinder) (L : Levels) (c C h : ℝ) :=
  ∀ n m, NearEnergy v M L c h n m → ∀ σ f, CMode v M h m (L h n m σ) f →
    |logD 1 (fun t => (cylinderForm v M t m f f).re) h -
      2*((meridianK M h n)^2 + (h*m)^2)| ≤ C * (if M.toroidal then h^2 else h)

lemma fixed (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) (hs : S.L.potential = v.lower)
    (L : Levels) (c C : ℝ) (hp : 0 < c) :
    ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), BandAt v M S L c C h → FormBound v M L c A h := by
  obtain ⟨d,hδ,ha⟩ := comparison hv hd hD hm hs L c C hp
  have hb := Envelope.beta hv hm.1 (Envelope.first_symbol hv hd hD hm)
  obtain ⟨B,hB,ht⟩ := sum_bound hv hm.1 hb (bounds hv hd hD hm hs) hδ
  obtain ⟨A,hA,hk⟩ := Doublet.kinetic hv hm.1 hb hδ S
  have hp' := Meridian.positive
  refine ⟨(2*A+B)/period,by positivity,?_⟩
  filter_upwards [ha,ht,OpTime.neighborhood hm.1] with h he h₀ hr H n m hn σ f hf
  have hx : m = 0 := hn.1.resolve_left (by simp [hm.2.1])
  subst m
  let p := H.point hn
  obtain ⟨X,hX⟩ := he H n hn σ f hf
  let Y := Meridian.lift S hf.1
  have h₁ : |total M h Y| ≤ B*h := h₀ p rfl Y X hX
  have h₂ : |(h*M.ρ)^2 * ‖Meridian.X S.A Y‖^2 - (meridianK M h n)^2 * Rayleigh.mass Y|
      ≤ A*h := hk p Y X hX
  have hm' : Rayleigh.mass Y = period := by
    rw [Rayleigh.mass,show ‖J S.A Y‖ = Real.sqrt period from
      (read (Meridian.mem hf.1)).normal_iff.mp hf.2.1,Real.sq_sqrt hp'.le]
  rw [hm'] at h₂
  simp only [Nat.cast_zero,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    add_zero,hm.2.1,Bool.false_eq_true,ite_false]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp',mul_comm _ period,← abs_of_pos hp',← abs_mul]
  rw [mul_sub,log_formula hs hr hf.1,abs_le]
  unfold Y at h₁ h₂
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]


end Corner.FormSpeed
