module
public import Resonant.ShapeZone.Orbit
public import Resonant.Orientation.Stable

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

open Quartic
variable {U F : ι → Wave} {Y Z₀ : ι → Meridian.H}

lemma gram_limit (hf : ∀ i, rapidWave (F i))
    (he : ∀ᶠ i in R.l, ShapeFrame.Coordinates (U i) (Y i) (Z₀ i) ‖bracket (F i) (U i)‖
      (bracket (star (U i)) (F i)))
    (hl : Tendsto (fun i => waveNorm (F i - U i)) R.l (𝓝 0)) :
    Tendsto (fun i => ShapeFrame.measure (Y i) (Z₀ i)) R.l (𝓝 (1,0)) := by
  have ha : Tendsto (fun i => ‖bracket (F i) (U i)‖) R.l (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
    filter_upwards [he] with i hi
    have E := hi.duo
    have ht := Orientation.distance E.fst (hf i) E.fst
    rw [Orientation.unit_norm E.fst E.left_norm,one_mul,E.left_norm,norm_one,
      ← bracket_conj (hf i) E.fst,Complex.norm_conj] at ht
    exact ht
  have hb : Tendsto (fun i => bracket (star (U i)) (F i)) R.l (𝓝 0) := by
    apply squeeze_zero_norm' _ hl
    filter_upwards [he] with i hi
    have E := hi.duo
    have ht := Quartic.norm_bound E.snd (sub_rapid (hf i) E.fst)
    rw [bracket_sub E.snd (hf i) E.fst,E.symm,sub_zero,
      Orientation.unit_norm E.snd E.right_norm,one_mul] at ht
    exact ht
  have ht := ((ha.pow 2).add (hb.norm.pow 2)).prodMk_nhds
    ((ha.ofReal.const_mul 2).mul hb)
  simp only [one_pow,_root_.norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at ht
  exact ht.congr' (he.mono fun _ hi => hi.gram.symm)

def wave (B : Block v P) (n m : ℕ) (p : Plane) :=
  ShapeFrame.waves B p.1 p.2 n m

def flight (B : Block v P) (d : ι → ℝ) (R : Regime ι) (N M : ι → ℕ) (i : ι) (y : Hub) :=
  Orbit.action y.2 (rep (wave B (N i) (M i) (shift d R i y)))

def Close (B : Block v P) (d : ι → ℝ) (R : Regime ι) (N M : ι → ℕ) :=
  Tendsto (fun i => waveNorm (ShapeFrame.seed v (N i) -
    wave B (N i) (M i) (d i,R.h i))) R.l (𝓝 0)

lemma coordinates (J : B.Interval ε) (hp : p ∈ B.box ε) (hs : S.L.potential = v.lower)
    (hr : 0 < rad A p) (hn : n ≠ 0)
    (H : Rim (B.levels p.1) p.2 n m (mid v n m p) (rad A p)) :
    ShapeFrame.Coordinates (wave B n m p)
      (pr B S A n m (ShapeFrame.seed v n) p)
      (pr B S A n m (star (ShapeFrame.seed v n)) p)
      ‖bracket (ShapeFrame.seed v n) (wave B n m p)‖
      (bracket (star (wave B n m p)) (ShapeFrame.seed v n)) := by
  have hd := (J.regular _ hp.1 _ hp.2).toValid
  have ho := fun k => (B.exact_levels hd).ordered k m
  have he := ShapeFrame.choice B.cal H hn hs hd ho
  exact ShapeFrame.coordinates H hn hr hs hd ho he.1 (ShapeFrame.seed_rapid B.cal n) he.2

end Corner.ShapeZone
