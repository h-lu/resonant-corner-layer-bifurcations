module
public import Resonant.Shear.Entries
public import Resonant.Duo.Level

@[expose] public noncomputable section
namespace Corner.Flux
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}


def potWave (v : Normal) (u : Wave) : Wave := fun z x => ((2*v.lower z:ℝ):ℂ)*u z x

lemma pot_mem (hv : Calibrated v) (hu : rapidWave u) : WaveL2 (potWave v u) := by
  obtain ⟨C,hC,he⟩ := hv.lower.2.2
  have hx : Fast (potWave v u) := by
    apply (fast hu).poly 1 (show 0 < 2*(1+C) by positivity)
    intro z x
    rw [potWave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,pow_one]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hz : |v.lower z| ≤ C + |z| := by
      simpa using (abs_add_le (v.lower z - |z|) |z|).trans (add_le_add (he z) le_rfl)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [abs_nonneg z]
  exact hx.mem ((Complex.continuous_ofReal.comp
    (continuous_const.mul (hv.lower.1.continuous.comp continuous_fst))).mul hu.1.continuous)

lemma shifted (hs : S.L.potential = v.lower) (u : Wave) :
    times S.A (times S.A u) = potWave v u + ((S.d-1:ℝ):ℂ) • u := by
  funext z x
  have he := S.shift.equation z
  rw [hs] at he
  have ht := congrArg Complex.ofReal he
  simp only [times,potWave,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  push_cast at ht ⊢
  linear_combination (u z x) * ht

lemma potential_pair (hv : Calibrated v) (hs : S.L.potential = v.lower)
    (hu : rapidWave u) (s : graph S.A) :
    ⟪Meridian.B S.A s,Meridian.B S.A (Meridian.lift S hu)⟫_ℂ =
      ⟪J S.A s,rep (potWave v u)⟫_ℂ + ((S.d-1:ℝ):ℂ)*⟪J S.A s,rep u⟫_ℂ := by
  have hh := lifted S hu
  have he : linked S.A (Meridian.B S.A (Meridian.lift S hu))
      (rep (potWave v u) + ((S.d-1:ℝ):ℂ) • rep u) := by
    apply link hh.weight
    change Rep _ (times S.A (times S.A u))
    rw [shifted hs]
    exact (read (pot_mem hv hu)).add ((read (Meridian.mem hu)).smul _)
  rw [(link_graph s).pairing he,inner_add_right,inner_smul_right]

lemma parts (s : graph S.A) (hf : rapidWave f) :
    ⟪Meridian.Z S.A s,rep f⟫_ℂ = -⟪J S.A s,rep (dz f)⟫_ℂ ∧
    ⟪X S.A s,rep f⟫_ℂ = -⟪J S.A s,rep (dx f)⟫_ℂ := by
  obtain ⟨hz,hx⟩ := weak_graph s hf
  constructor
  · rw [← inner_conj_symm,← inner_conj_symm (𝕜 := ℂ) (J S.A s),eq_neg_of_add_eq_zero_left
      (add_comm _ _ |>.trans hz),map_neg]
  rw [← inner_conj_symm,← inner_conj_symm (𝕜 := ℂ) (J S.A s),eq_neg_of_add_eq_zero_left
    (add_comm _ _ |>.trans hx),map_neg]


end Corner.Flux
