module
public import Resonant.CylinderOp.Germ

@[expose] public noncomputable section
namespace Corner.CylinderOp
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {D₀ : Cylinder} {ρ σ : ℝ} {V : Matrix} {u₀ w₀ : Triple}
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {u₀' w₀' y₀' : Packet r₀}
  {i₀ : Fin r₀} {m₀ : ℤ}
variable {F₀ G₀ : JetPull.Slot → ℂ} {φ : ℝ} {q₀ : JetPull.Slot}


lemma cancellation (hd : Valid M h) (hu : Local u (loc M h p)) (hw : Local w (loc M h p)) :
    dz (pushZ M h u w) p.1 p.2 + dx (pushX M h w) p.1 p.2 =
      (h:ℂ)^2 * (M.a p.2:ℂ) * (stretch M h (dz u) p.1 p.2 +
        stretch M h (dx w) p.1 p.2) := by
  have ha := (hd.sm.differentiable (by simp) p.2).hasDerivAt.ofReal_comp
  have hz : dz (pushZ M h u w) p.1 p.2 = _ :=
    (((stretch_z hu).const_mul (h:ℂ)).sub
      (((((hasDerivAt_id' p.1).ofReal_comp.const_mul ((h:ℂ)^2)).mul_const
        ((deriv M.a p.2:ℝ):ℂ))).mul (stretch_z hw))).deriv
  have hx : dx (pushX M h w) p.1 p.2 = _ :=
    ((ha.const_mul ((h:ℂ)^2)).mul (stretch_x hd hw)).deriv
  rw [hz,hx]
  push_cast
  ring

def div (M : Cylinder) (f : Wave) : Wave :=
  dz (radial M f) + dx (longitudinal M f)

lemma divergence (hm : ModelSmooth M) (hd : Valid M h) (S : Scale)
    (hp : central h p) (hf : ∀ᶠ q in 𝓝 (loc M h p), Local f q)
    (hu : Local (radial M f) (loc M h p)) (hw : Local (longitudinal M f) (loc M h p))
    (he : Agrees p g (pull M h f)) (hg : rapidWave g) :
    factor M h p.1 p.2 * main S M h g p.1 p.2 =
      (fV M h p:ℂ) * (factor M h p.1 p.2 * g p.1 p.2) -
      (h:ℂ)^2 * (M.a p.2:ℂ) * stretch M h (div M f) p.1 p.2 := by
  have ht := (hp.near.and ((hd.loc_smooth.continuous.continuousAt.eventually hf).and
    he.near)).mono fun _ hi => transported hm hd S hi.1 hi.2.1 hi.2.2
  have hz : Agrees p (factor M h * flux S M h 1 g)
      (pushZ M h (radial M f) (longitudinal M f)) := ht.mono fun _ hi => hi.1
  have hx : Agrees p (factor M h * flux S M h 2 g)
      (pushX M h (longitudinal M f)) := ht.mono fun _ hi => hi.2
  rw [weighted hm hd S hp hg,hz.z_eq,hx.x_eq,sub_sub,cancellation hd hu hw]
  rfl

lemma conjugate (hm : ModelSmooth M) (hd : Valid M h) (S : Scale)
    (hp : central h p) (hf : ∀ᶠ q in 𝓝 (loc M h p), Local f q)
    (hu : Local (radial M f) (loc M h p)) (hw : Local (longitudinal M f) (loc M h p))
    (he : Agrees p g (pull M h f)) (hg : rapidWave g) :
    main S M h g p.1 p.2 = (fV M h p:ℂ) * g p.1 p.2 -
      (h:ℂ)^2 * factor M h p.1 p.2 * (valB M h p:ℂ)^2 *
        (stretch M h (div M f) p.1 p.2 / (jac M (radius M h p) p.2:ℂ)) := by
  have ha : factor M h p.1 p.2 ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hd.valU_pos hp.band).ne'
  have hj : (jac M (radius M h p) p.2:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (jac_pos hd.toFrame (hd.cpos _ hp.band) (hd.bpos _ hp.band)).ne'
  apply mul_left_cancel₀ ha
  rw [divergence hm hd S hp hf hu hw he hg]
  field_simp
  linear_combination (h:ℂ)^2 * stretch M h (div M f) p.1 p.2 * val_sq hd hp.band

end Corner.CylinderOp
