module
public import Resonant.Directional.Agreement

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {d : Data N} {U F : Family N} {χ : RealChart N}
  {φ ψ g : Field N} {u v w : X B} {i : ℕ} {h H a b δ r t x y μ L A₀ T p K β : ℝ}


open Corner.Germ

structure Ready (B : Base N) (d : Data N) (U : Family N) (χ : RealChart N)
    (H L T δ β c t : ℝ) : Prop where
  slice : Slice B d U χ H L T t
  unique : Uniqueness B c
  pos : 0 < δ
  par : ContDiffAt ℝ ∞ (parD B d U χ H δ) t
  span : ContDiffAt ℝ ∞ (spanD B χ δ) t
  inside : ScalarModel.Domain (parD B d U χ H δ t) (δ^5) (spanD B χ δ t) (H^T) (H^L) (H^β)
  critical : |(ScalarModel.form (X B)).center (parD B d U χ H δ t) (δ^5)| ≤ H^T
  check : ∀ x, |x| ≤ H^T → LocalTest (B := B) c (parD B d U χ H δ t,x/δ^5)
  small : ∀ x, |x| ≤ H^T → ‖(δ^4)⁻¹ • waveD B χ t x‖ < c ∧ ‖waveD B χ t x‖ ≤ H^L/8

namespace Ready
variable {c : ℝ} (s : Ready B d U χ H L T δ β c t)
include s

lemma same (hx : |x| ≤ H^T) : matchWave B d U χ H δ t x :=
  s.slice.agree hx s.unique s.pos (s.check x hx) (s.small x hx).1

lemma complete : CompletionAt d U H t (δ^5) (H^T) (H^L) (H^β)
    χ (parD B d U χ H δ) (spanD B χ δ) := by
  have hd := s.inside
  have hi := identify s.slice.minimum hd.horizontal hd.vertical s.critical
    (fun x hx => (s.check x hx).direct)
    (fun x hx => s.slice.height hx s.pos (s.check x hx).valid (s.same hx))
  refine ⟨hd,s.par,s.span,s.slice.smooth,hi.1,fun x hx => s.slice.graph hx,hi.2,?_,?_⟩
  · intro x hx
    rw [hi.2 x hx]
    exact (s.check x hx).direct.recover hd.horizontal hd.vertical
  · exact fun y hy => s.slice.only s.pos (fun _ hx => s.same hx)
      (fun _ hx => (s.small _ hx).2) (hd.line y hy)

end Ready

def completeChart (B : Base N) (d : Data N) (U : Family N) (χ : RealChart N) (H δ : ℝ) :=
  finish χ (parD B d U χ H δ) (spanD B χ δ)

def completeLevel (B : Base N) (d : Data N) (U : Family N) (χ : RealChart N) (H δ : ℝ) :=
  ScalarModel.analyticFamily (parD B d U χ H δ) (spanD B χ δ)

lemma ready_spectrum {c : ℝ}
    (s : ∀ t ∈ timeBox H p, Ready B d U χ H L T δ β c t) :
    GraphSpectrum d U H L T p β (completeChart B d U χ H δ) (completeLevel B d U χ H δ) :=
  graph_spectrum L T p β fun _ ht => (s _ ht).complete
end Corner.Directional
