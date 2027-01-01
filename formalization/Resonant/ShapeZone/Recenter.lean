module
public import Resonant.ShapeZone.Core

@[expose] public noncomputable section
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (Ready)
variable {B : Block v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}

open Isolate (from_move)
variable {b₀ : Bool} {F : ι → Plane → Wave}

lemma zero_of_near (hw : JetPull.Near R (fun _ => 0) w) : Tendsto w R.l (𝓝 0) := by
  simpa only [JetPull.Near,sub_zero] using hw

lemma path_move {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : ι → X} {G : ι → X → Y} {τ : ι → ℝ}
    (ht : Tendsto τ R.l (𝓝 0)) (hg : Path (Isolate.move ht) a b₀ n G) :
    Path R a b₀ n G :=
  Run.of_iterated hg.reg (fun k hk => from_move ht (hg.iterated k hk))

lemma recenter (hw : JetPull.Near R (fun _ => 0) w) {G : ι → Hub → Meridian.H}
    (hg : Path R (fun _ => (0:Hub)) b₀ n G) :
    Path R w b₀ n (fun i y => G i (y - w i)) := by
  have ha := hw.control (Cost.const R 0)
  refine chain (G := G) ?_ ((JetPull.identity ha n).sub (Run.fixed ha))
  simpa only [sub_self] using hg

def bundle (F : ι → Plane → Wave) (d : ι → ℝ) (R : Regime ι) (i : ι) (y : Hub) :=
  Orbit.action y.2 (rep (F i (shift d R i y)))

lemma shift_back (d : ι → ℝ) (hw : Tendsto w R.l (𝓝 0)) (i : ι) (y : Hub) :
    shift (drift d w) (Isolate.move (time_zero hw)) i (y-w i) = shift d R i y := by
  simp only [shift,Isolate.move,timeH,drift,Prod.fst_sub,Prod.snd_sub,mul_assoc,← Real.exp_add,
    add_sub_cancel]

lemma adjust (r t : Orbit.Param) (Y : Meridian.H) :
    Orbit.action t Y = phase (-((t-r).2 * r.1.1)) • Orbit.action r (Orbit.action (t-r) Y) := by
  rw [Orbit.compose,add_sub_cancel,smul_smul,← Orbit.phase_add,neg_add_cancel,Orbit.phase_zero,one_smul]

lemma bundle_path (hw : JetPull.Near R (fun _ => 0) w)
    (hg : Path (Isolate.move (time_zero (zero_of_near hw))) (fun _ => (0:Hub)) b₀ n
      (bundle F (drift d w) (Isolate.move (time_zero (zero_of_near hw))))) :
    Path R w b₀ n (bundle F d R) := by
  have ha := hw.control (Cost.const R 0)
  have ht := isometry (fun i => Orbit.action (w i).2) (recenter hw (path_move _ hg))
  have hf := ((JetPull.identity ha n).sub (Run.fixed ha)).clm
    (ContinuousLinearMap.snd ℝ Plane Orbit.Param)
  have hx := hf.clm (ContinuousLinearMap.snd ℝ Plane ℝ)
  have hz := ((ha.clm (ContinuousLinearMap.snd ℝ Plane Orbit.Param)).clm
    (ContinuousLinearMap.fst ℝ Plane ℝ)).clm (ContinuousLinearMap.fst ℝ ℝ ℝ)
  refine (ContourJets.cmul (phase_path (hx.mul (Run.fixed hz)).neg) ht).congr ?_
  filter_upwards with i
  filter_upwards with y
  simp only [bundle,Prod.snd_sub]
  rw [shift_back d (zero_of_near hw) i y]
  exact adjust (w i).2 y.2 _

def Leading (B : Block v P) (K : Set ℝ) (γ : ℝ) :=
  ∀ {ι : Type} {d : ι → ℝ} {R : Regime ι} {N M : ι → ℕ},
    Zone v K γ d R N M → Close B d R N M

lemma Core.control (Z : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : Ready B K S γ C ε) (hl : Leading B K γ) :
    Controlled R (fun _ => (0:Hub)) (flight B d R N M) := by
  intro w hw n
  have he := Z.shifted hk hi H.ground.pos (zero_of_near hw)
  exact bundle_path (F := fun i => wave B (N i) (M i)) hw (he.flight_path H (hl he) n)

end Corner.ShapeZone
