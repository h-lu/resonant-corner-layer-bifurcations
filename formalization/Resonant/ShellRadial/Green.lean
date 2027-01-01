module
public import Resonant.ShellRadial.Pair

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

lemma op_cont (Vh : ContinuousOn V₀ band) (hf : Profile f) (N : ℕ) (h L : ℝ) :
    ContinuousOn (op N h L V₀ f) band := by
  intro r hr
  have h₁ := (hf.reg r hr).derivWithin (by decide : (1:ℕ∞ω)+1 ≤ 2)
  have h₂ := h₁.derivWithin (by decide : (0:ℕ∞ω)+1 ≤ 1)
  have hn := (band_pos hr).ne'
  have h₃ := h₁.continuousAt.continuousWithinAt (s := band)
  have h₄ := h₂.continuousAt.continuousWithinAt (s := band)
  exact (continuousWithinAt_const.mul (h₄.add ((continuousWithinAt_const.div
    continuousWithinAt_id hn).mul h₃))).add (((continuousWithinAt_const.div
      (continuousWithinAt_id.pow 2) (pow_ne_zero _ hn)).add (Vh r hr)).mul (hf.cont r hr))

lemma P_cont (hF : ContinuousOn F d.closed) (hp : ClassicalField d p) (h : ℝ)
    (hd : Geometry d) : ContinuousOn (P d h F p) d.closed :=
  ((continuousOn_const.mul (lap_cont hp.1)).add ((continuousOn_const.mul
    (hF.sub (fun x hx => (hd.mean_smooth x hx).continuousAt.continuousWithinAt))).mul
      (Nonlinear.classical_cont hp))).div_const h

lemma self_adjoint (hd : Geometry d) (hh : 0 < h) (hF : ContinuousOn F d.closed)
    (hp : ClassicalField d p) (hq : ClassicalField d q) :
    Pairing d (P d h F p) q = Pairing d (P d h F q) p := by
  have ht (u v : Field N) (hu : ClassicalField d u) (hv : ClassicalField d v) :
      IntegrableOn (fun x => P d h F u x * v x) d.Ω :=
    (((P_cont hF hu h hd).mul (Nonlinear.classical_cont hv)).integrableOn_compact
      hd.compact).mono_set subset_closure
  rw [Pairing,Pairing,← sub_eq_zero,← integral_sub (ht p q hp hq) (ht q p hq hp)]
  have he : (fun x => P d h F p x * q x - P d h F q x * p x) =
      (fun x => -h^2 * (Lap p x * q x - Lap q x * p x)) := by
    funext x
    rw [P,P,Lin,Lin]
    field_simp
    ring
  rw [he,integral_const_mul,symmetric hd hp hq,mul_zero]

lemma radial_cont (hh : 0 < h) (hV : radialPotential F h V₀) (hc : ContinuousOn V₀ band) :
    ContinuousOn F (shell N).closed := by
  have he : ContinuousOn (fun x : E N => V₀ ‖x‖ * h / 2) (shell N).closed :=
    ((hc.comp continuous_norm.continuousOn (fun _ hx => closed_bounds hx)).mul
      continuousOn_const).div_const _
  apply he.congr
  intro x hx
  dsimp only
  rw [← hV x hx,div_mul_cancel₀ _ hh.ne',mul_div_cancel_left₀ _ two_ne_zero]


end Corner.ShellRadial
