module
public import Resonant.WaveBounds.Interpolate

@[expose] public noncomputable section
namespace Corner.SupWave
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}


/-- A bound assembled from finitely many weighted L² seminorms. -/
inductive Majorant : (Wave → ℝ) → Prop where
  | word (s : List Letter) : Majorant (fun f => waveNorm (run s f))
  | add {K B : Wave → ℝ} (hk : Majorant K) (hb : Majorant B) : Majorant (fun f => K f + B f)
  | scale {K : Wave → ℝ} {c : ℝ} (hc : 0 ≤ c) (hk : Majorant K) : Majorant (fun f => c * K f)

namespace Majorant

lemma nonneg (hk : Majorant K) (f : Wave) : 0 ≤ K f := by
  induction hk with
  | word => exact Quartic.wave_nonneg _
  | add _ _ i j => exact add_nonneg i j
  | scale h _ i => exact mul_nonneg h i

lemma pre (hk : Majorant K) (D : Letter) : Majorant (fun f => K (gen D f)) := by
  induction hk with
  | word s => simpa only [Words.append,run] using word (s++[D])
  | add _ _ i j => exact i.add j
  | scale h _ i => exact scale h i

lemma uniform (hk : Majorant K) (hf : UniformWords F) :
    ∃ C > 0, ∀ i, K (F i) ≤ C := by
  induction hk with
  | word s => exact hf s
  | add _ _ i j =>
    obtain ⟨C,hC,h⟩ := i
    obtain ⟨D,hD,g⟩ := j
    exact ⟨C+D,by positivity,fun a => add_le_add (h a) (g a)⟩
  | @scale K c hc _ i =>
    obtain ⟨C,hC,h⟩ := i
    exact ⟨c*C+1,by positivity,fun a =>
      (mul_le_mul_of_nonneg_left (h a) hc).trans (le_add_of_nonneg_right zero_le_one)⟩

lemma small (hk : Majorant K) (hf : ∀ s, Cost R true (fun i => waveNorm (run s (F i)))) :
    Cost R true (fun i => K (F i)) := by
  induction hk with
  | word s => exact hf s
  | add _ _ i j => exact i.add j
  | scale _ _ i => exact i.mul_left (Cost.const R _)

lemma sub (hk : Majorant K) (hf : rapidWave f) (hg : rapidWave g) :
    K (f-g) ≤ K f + K g := by
  induction hk with
  | word s =>
    simp only [run_sub s hf hg]
    have ht := Trial.wave_add (Words.rapid s hf) (smul_rapid (Words.rapid s hg) (-1))
    rw [Trial.wave_smul (Words.rapid s hg),norm_neg,norm_one,one_mul,neg_one_smul,
      ← sub_eq_add_neg] at ht
    exact ht
  | add _ _ i j => exact (add_le_add i j).trans_eq (add_add_add_comm ..)
  | scale h _ i => exact (mul_le_mul_of_nonneg_left i h).trans_eq (mul_add ..)

lemma mul (hk : Majorant K) (hf : rapidWave f) (α : ℂ) :
    K (α • f) = ‖α‖ * K f := by
  induction hk with
  | word s => simp only [run_mul s hf,Trial.wave_smul (Words.rapid s hf)]
  | add _ _ i j => simp only [i,j,mul_add]
  | scale h _ i => dsimp only; rw [i,mul_left_comm]

end Majorant


end Corner.SupWave
