module
public import Resonant.ShapeRemainder.Difference
public import Resonant.WaveBounds.Interpolate

@[expose] public noncomputable section
namespace Corner.ShapeRemainder
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (Ready)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : Block v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)

lemma moved_down {τ : ℕ × ι → ℝ} (ht : Tendsto τ (orders R).l (𝓝 0)) :
    ∀ᶠ j in (atTop : Filter ℕ),
      Tendsto (fun i => timeH (R.h i) (τ (j,i))) R.l (𝓝[>] 0) := by
  have hh : ∀ᶠ i in (orders R).l, Real.exp (τ i) ≤ 2 :=
    ht.rexp.eventually (ge_mem_nhds (by simp : Real.exp 0 < 2))
  filter_upwards [eventually_orders.mp hh] with j hj
  have hu : ∀ᶠ i in R.l, 0 < timeH (R.h i) (τ (j,i)) :=
    R.pos.mono fun _ hi => mul_pos hi (Real.exp_pos _)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,hu⟩
  apply squeeze_zero' (hu.mono fun _ h => h.le)
    _ (show Tendsto (fun i => R.h i*2) R.l (𝓝 0) by simpa using R.zero.mul_const 2)
  exact (R.pos.and hj).mono fun _ hi => mul_le_mul_of_nonneg_left hi.2 hi.1.le

lemma moved_powers {τ : ℕ × ι → ℝ} (ht : Tendsto τ (orders R).l (𝓝 0)) :
    Cost (orders R) true (fun i => (timeH (R.h i.2) (τ i))^i.1) := by
  apply Isolate.from_move ht
  intro a
  apply eventually_orders.mpr
  filter_upwards [moved_down ht,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop a)] with j hj ha
  filter_upwards [hj.eventually (Ioc_mem_nhdsGT one_pos)] with i hi
  change ‖timeH (R.h i) (τ (j,i)) ^ j‖ ≤ timeH (R.h i) (τ (j,i)) ^ a
  rw [Real.norm_of_nonneg (pow_nonneg hi.1.le _),← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 ha

lemma moved_both {τ d' : ℕ × ι → ℝ} (ht : Tendsto τ (orders R).l (𝓝 0))
    (J : Zone v K γ d' (Isolate.move ht) (up N) (up M)) (H : Ready B K S γ C ε)
    (hZ : ShapePeel.Expansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E) :
    ∀ᶠ i in (orders R).l,
      waveNorm (ShapeTrial.approx U (ShapeSelect.length i.1) (d' i) ((Isolate.move ht).h i) (N i.2)
        - ShapeFrame.waves B (d' i) ((Isolate.move ht).h i) (N i.2) (M i.2)) ≤
      127*((Isolate.move ht).h i)^i.1 := by
  apply eventually_orders.mpr
  filter_upwards [moved_down ht,eventually_gt_atTop 0,(eventually_orders (R := R)).mp J.shape,
    (eventually_orders (R := R)).mp J.bound,(eventually_orders (R := R)).mp J.high]
    with j hj hp h₁ h₂ h₃
  let T : Regime ι := ⟨R.l,fun i => timeH (R.h i) (τ (j,i)),hj⟩
  have he : Zone v K γ (fun i => d' (j,i)) T N M := ⟨h₁,h₂,h₃⟩
  exact (ShapeSelect.both H he hZ ha hp).mono fun _ hi => hi.2

end Corner.ShapeRemainder
