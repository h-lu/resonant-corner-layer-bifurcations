module
public import Resonant.CylinderOp.Divergence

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


lemma near (hf : ContDiffAt ℝ ∞ (Function.uncurry f) p) : ∀ᶠ q in 𝓝 p, Local f q := by
  exact ((hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h =>
    h.differentiableAt (by simp)

lemma z_regular (hf : ContDiffAt ℝ ∞ (Function.uncurry f) p) :
    ContDiffAt ℝ ∞ (Function.uncurry (dz f)) p := by
  refine (((hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((1,0):Plane))))).congr_of_eventuallyEq ?_
  exact (near hf).mono fun _ h => h.z_eq

lemma x_regular (hf : ContDiffAt ℝ ∞ (Function.uncurry f) p) :
    ContDiffAt ℝ ∞ (Function.uncurry (dx f)) p := by
  refine (((hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1):Plane))))).congr_of_eventuallyEq ?_
  exact (near hf).mono fun _ h => h.x_eq

lemma speed_regular (hm : Strip.Frame M) (hc : 0 < M.c p.1 p.2) :
    ContDiffAt ℝ ∞ (Function.uncurry (speed M)) p :=
  ((hm.sm.comp contDiff_snd).contDiffAt.mul (hm.cs hc)).div_const _

lemma jac_regular (hm : Strip.Frame M) (hc : 0 < M.c p.1 p.2) :
    ContDiffAt ℝ ∞ (Function.uncurry (jac M)) p := by
  unfold Function.uncurry jac
  by_cases he : M.toroidal = true
  · simpa only [Function.uncurry,he,ite_true] using
      (speed_regular hm hc).mul hm.bs.contDiffAt
  simp [he]
  exact speed_regular hm hc

lemma radial_regular (hm : Strip.Frame M) (hc : 0 < M.c p.1 p.2)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) p) : Local (radial M f) p :=
  ((Complex.ofRealCLM.contDiff.contDiffAt.comp p (jac_regular hm hc)).mul
    (z_regular hf)).differentiableAt (by simp)

lemma longitudinal_regular (hm : Strip.Frame M) (hc : 0 < M.c p.1 p.2)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) p) : Local (longitudinal M f) p := by
  have he := (jac_regular hm hc).div ((speed_regular hm hc).pow 2)
    (pow_ne_zero 2 (speed_pos hm hc).ne')
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp p he).mul
    (x_regular hf)).differentiableAt (by simp)

def pairOf (q : JetPull.Slot) : Plane := (q.1,q.2.1)
def scalePoint (M : Cylinder) (h : ℝ) (q : JetPull.Slot) : JetPull.Slot :=
  (radius M h (pairOf q),q.2)
def wrap (M : Cylinder) (h : ℝ) (F : Space) : Space :=
  fun q => factor M h q.1 q.2.1 * F (scalePoint M h q)
def geomLap (M : Cylinder) (F : Space) (q : JetPull.Slot) :=
  div M (slice F q.2.2) q.1 q.2.1 / (jac M q.1 q.2.1:ℂ) +
    angle F q / (M.b q.1 q.2.1:ℂ)^2

lemma angle_wrap (M : Cylinder) (h : ℝ) (F : Space) (q : JetPull.Slot) :
    angle (wrap M h F) q = factor M h q.1 q.2.1 * angle F (scalePoint M h q) := by
  simp only [angle,wrap,scalePoint,pairOf,deriv_const_mul_field']

lemma slice_agrees (he : G₀ =ᶠ[𝓝 q₀] wrap M h F₀) :
    Agrees (pairOf q₀) (slice G₀ q₀.2.2) (pull M h (slice F₀ q₀.2.2)) := by
  have ht : Tendsto (fun p : Plane => (p.1,p.2,q₀.2.2)) (𝓝 (pairOf q₀)) (𝓝 q₀) :=
    continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds tendsto_const_nhds)
  exact ht.eventually he

lemma angle_congr (he : G₀ =ᶠ[𝓝 q₀] F₀) : angle G₀ q₀ = angle F₀ q₀ := by
  have ht : Tendsto (fun φ => (q₀.1,q₀.2.1,φ)) (𝓝 q₀.2.2) (𝓝 q₀) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have hx : (fun φ => G₀ (q₀.1,q₀.2.1,φ)) =ᶠ[𝓝 q₀.2.2] (fun φ => F₀ (q₀.1,q₀.2.1,φ)) :=
    ht.eventually he
  exact hx.deriv.deriv_eq

end Corner.CylinderOp
