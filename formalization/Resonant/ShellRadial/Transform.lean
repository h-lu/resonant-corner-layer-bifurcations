module
public import Resonant.ShellRadial.Products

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

def energy (N : ℕ) (h L : ℝ) (V f : Line) := radialInt N (op N h L V f * f)

lemma local_identity (hf : Profile f) (hu : Profile u) (hr : r ∈ interiorR)
    (N : ℕ) (h L : ℝ) (V : Line) :
    op N h L V (f*u) r * (f*u) r - op N h L V f r * (f*(u*u)) r -
      h^2 * ((f*deriv u) * (f*deriv u)) r =
      1/2 * (op N h L V (f*(u*u)) r * f r - op N h L V f r * (f*(u*u)) r) := by
  have hb := inner_band hr
  simp only [op,second_mul hf hu hr,second_mul hf (hu.mul hu) hr,second_mul hu hu hr,
    deriv_mul (hf.diff hb) ((hu.mul hu).diff hb),deriv_mul (hf.diff hb) (hu.diff hb),
    deriv_mul (hu.diff hb) (hu.diff hb),Pi.mul_apply]
  ring

lemma transform (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : Profile f) (hu : Profile u) (L : ℝ) :
    energy N h L V₀ (f*u) = radialInt N (op N h L V₀ f * (f*(u*u))) +
      h^2 * radialInt N ((f*deriv u) * (f*deriv u)) := by
  have ha := hf.mul hu
  have hb := hf.mul (hu.mul hu)
  have hd : ContinuousOn (f*deriv u) band :=
    hf.cont.mul (fun _ hr => (hu.diff' hr).continuousAt.continuousWithinAt)
  have hu' : ContinuousOn (h^2 • ((f*deriv u) * (f*deriv u))) band :=
    continuousOn_const.smul (hd.mul hd)
  have h₁ := (op_cont hc ha N h L).mul ha.cont
  have h₂ := (op_cont hc hf N h L).mul hb.cont
  have h₃ := (op_cont hc hb N h L).mul hf.cont
  have he := rad_congr N (f := (op N h L V₀ (f*u) * (f*u) - op N h L V₀ f * (f*(u*u))) -
    h^2 • ((f*deriv u) * (f*deriv u))) (g := (1/2:ℝ) •
      (op N h L V₀ (f*(u*u))*f - op N h L V₀ f * (f*(u*u))))
    (fun r hr => local_identity hf hu hr N h L V₀)
  rw [rad_sub N (h₁.sub h₂) hu',rad_sub N h₁ h₂,rad_smul,rad_smul,rad_sub N h₃ h₂,
    radial_symmetric hN hh hc hb hf L,sub_self,mul_zero] at he
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he)

lemma energy_congr (he : EqOn f g interiorR) (N : ℕ) (h L : ℝ) (V : Line) :
    energy N h L V f = energy N h L V g := by
  apply rad_congr
  intro r hr
  have hz := he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr)
  simp only [op,Pi.mul_apply,hz.eq_of_nhds,hz.deriv_eq,hz.deriv.deriv_eq]


end Corner.ShellRadial
