module
public import Resonant.Flux.Norm

@[expose] public noncomputable section
namespace Corner.Flux
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}


def errorFactor (M : Cylinder) := baseSize * (1 + 3 * Rungs.constant M)

lemma factor_pos (hm : ModelSmooth M) : 0 < errorFactor M := by
  have he := Rungs.constant_pos hm
  have hb := base_pos
  unfold errorFactor
  positivity

structure Trial (v : Normal) (M : Cylinder) (S : Scale) (h t a c : ℝ)
    (u : Wave) (G : Axis → Wave) : Prop where
  wave : rapidWave u
  rows : ∀ i, rapidWave (G i)
  bulk : Major (total v M h t a u G) c
  row : ∀ i, Major (rowWave S M h u i - (h:ℂ) • G i) c

lemma Trial.residual (H : Trial v M S h t a c u G)
    (hv : Calibrated v) (hs : S.L.potential = v.lower)
    (hm : ModelSmooth M) (hd : Valid M h) (ht : t ∈ Icc (0:ℝ) 1) :
    Duo.Residual M h (Rungs.family S M h t 0) a (errorFactor M * c) (Meridian.lift S H.wave) := by
  intro s
  rw [split hv hs hd H.wave H.rows]
  have hx := (flat_rep hv H.wave M h a).add ((div_rep H.rows h).smul ((t:ℂ)*h))
  have hu : WaveL2 (total v M h t a u G) := hx.mem
  have hj := (norm_inner_le_norm (𝕜 := ℂ) (J S.A s) (rep (total v M h t a u G))).trans
    (mul_le_mul (j_bound M h s) (H.bulk.bound (read hu)) (norm_nonneg _) (Real.sqrt_nonneg _))
  have hr := eval_bound hm hd.hp s (fun i => (H.row i).bound (remainder_rep hd H.wave H.rows i))
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
  exact (add_le_add hj ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hr)).trans_eq
    (by unfold errorFactor; ring)

lemma major_of_le (hf : Major f a) (he : a ≤ b) : Major f b :=
  fun _ _ => (hf _ _).trans he

lemma Trial.pair {G' : Axis → Wave} (H : Trial v M S h t a c u G)
    (H' : Trial v M S h t a c w G') (hv : Calibrated v) (hs : S.L.potential = v.lower)
    (hm : ModelSmooth M) (hd : Valid M h) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : Duo.Independent (Meridian.lift S H.wave) (Meridian.lift S H'.wave) b) :
    Duo.Pair M h (Rungs.family S M h t 0) a b (errorFactor M * c) :=
  ⟨_,_,hi,H.residual hv hs hm hd ht,H'.residual hv hs hm hd ht⟩


end Corner.Flux
