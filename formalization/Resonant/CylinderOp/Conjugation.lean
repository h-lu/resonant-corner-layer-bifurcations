module
public import Resonant.CylinderOp.Regular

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


lemma slice_regular (hf : ContDiffAt ℝ ∞ F₀ q₀) :
    ContDiffAt ℝ ∞ (Function.uncurry (slice F₀ q₀.2.2)) (pairOf q₀) :=
  hf.comp (pairOf q₀) (f := fun p => (p.1,p.2,q₀.2.2))
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

def response (M : Cylinder) (h b : ℝ) (F : Space) : Space := fun q =>
  (valB M h (pairOf q):ℂ)^2 *
    ((pot M h (pairOf q):ℂ) * F (scalePoint M h q) -
      (h:ℂ)^2 * geomLap M F (scalePoint M h q)) - (b:ℂ) * F (scalePoint M h q)

theorem conjugation (hm : ModelSmooth M) (hd : Valid M h) (S : Scale)
    (hp : central h (pairOf q₀)) (hf : ContDiffAt ℝ ∞ F₀ (scalePoint M h q₀))
    (he : G₀ =ᶠ[𝓝 q₀] wrap M h F₀) (hg : rapidWave (slice G₀ q₀.2.2)) (b : ℝ) :
    full S M h b G₀ q₀ = factor M h q₀.1 q₀.2.1 * response M h b F₀ q₀ := by
  let p := pairOf q₀
  have hc : 0 < M.c (loc M h p).1 (loc M h p).2 := hd.cpos _ hp.band
  have hb : (valB M h p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd.bpos _ hp.band).ne'
  have ht : ContDiffAt ℝ ∞ (Function.uncurry (slice F₀ q₀.2.2)) (loc M h p) :=
    slice_regular hf
  have hx := conjugate hm hd S hp (near ht) (radial_regular hd.toFrame hc ht)
    (longitudinal_regular hd.toFrame hc ht) (slice_agrees he) hg
  rw [full,angle_congr he,angle_wrap]
  change main S M h (slice G₀ q₀.2.2) p.1 p.2 - _ - _ = _
  rw [hx,fV,Complex.ofReal_mul,Complex.ofReal_pow,response,geomLap]
  change (valB M h p:ℂ)^2 * (pot M h p:ℂ) * G₀ q₀ -
      (h:ℂ)^2 * factor M h p.1 p.2 * (valB M h p:ℂ)^2 *
        (div M (slice F₀ q₀.2.2) (radius M h p) p.2 / (jac M (radius M h p) p.2:ℂ)) -
      (h:ℂ)^2 * (factor M h p.1 p.2 * angle F₀ (scalePoint M h q₀)) - (b:ℂ)*G₀ q₀ =
    factor M h p.1 p.2 * ((valB M h p:ℂ)^2 *
      ((pot M h p:ℂ) * F₀ (scalePoint M h q₀) - (h:ℂ)^2 *
        (div M (slice F₀ q₀.2.2) (radius M h p) p.2 / (jac M (radius M h p) p.2:ℂ) +
          angle F₀ (scalePoint M h q₀) / (valB M h p:ℂ)^2)) - (b:ℂ)*F₀ (scalePoint M h q₀))
  rw [show G₀ q₀ = factor M h p.1 p.2 * F₀ (scalePoint M h q₀) from he.eq_of_nhds]
  field_simp
  ring

end Corner.CylinderOp
