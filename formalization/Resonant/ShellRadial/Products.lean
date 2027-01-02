module
public import Resonant.ShellRadial.Retrieve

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

lemma Profile.diff (hf : Profile f) (hr : r ∈ band) : DifferentiableAt ℝ f r :=
  (hf.reg r hr).differentiableAt (by decide)

lemma Profile.diff' (hf : Profile f) (hr : r ∈ band) : DifferentiableAt ℝ (deriv f) r :=
  ((hf.reg r hr).derivWithin (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by decide)

lemma Profile.mul (hf : Profile f) (hg : Profile g) : Profile (f*g) := by
  refine ⟨fun r hr => (hf.reg r hr).mul (hg.reg r hr),?_,?_⟩
  · have hr : (1/2:ℝ) ∈ band := by norm_num [band]
    rw [deriv_mul (hf.diff hr) (hg.diff hr),hf.left,hg.left]
    ring
  have hr : (3/2:ℝ) ∈ band := by norm_num [band]
  rw [deriv_mul (hf.diff hr) (hg.diff hr),hf.right,hg.right]
  ring

lemma Profile.div (hf : Profile f) (hg : Profile g) (hn : ∀ r ∈ band, g r ≠ 0) : Profile (f/g) := by
  refine ⟨fun r hr => (hf.reg r hr).div (hg.reg r hr) (hn r hr),?_,?_⟩
  · have hr : (1/2:ℝ) ∈ band := by norm_num [band]
    rw [deriv_div (hf.diff hr) (hg.diff hr) (hn _ hr),hf.left,hg.left]
    ring
  have hr : (3/2:ℝ) ∈ band := by norm_num [band]
  rw [deriv_div (hf.diff hr) (hg.diff hr) (hn _ hr),hf.right,hg.right]
  ring

lemma second_mul (hf : Profile f) (hg : Profile g) (hr : r ∈ interiorR) :
    deriv (deriv (f*g)) r = deriv (deriv f) r * g r + 2*deriv f r*deriv g r +
      f r * deriv (deriv g) r := by
  have he : deriv (f*g) =ᶠ[𝓝 r] deriv f * g + f * deriv g := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact deriv_mul (hf.diff (inner_band hs)) (hg.diff (inner_band hs))
  have hb := inner_band hr
  rw [he.deriv_eq,deriv_add ((hf.diff' hb).mul (hg.diff hb)) ((hf.diff hb).mul (hg.diff' hb)),
    deriv_mul (hf.diff' hb) (hg.diff hb),deriv_mul (hf.diff hb) (hg.diff' hb)]
  ring


end Corner.ShellRadial
