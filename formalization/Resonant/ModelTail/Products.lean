module
public import Resonant.ModelTail.Uniform

@[expose] public noncomputable section
namespace Corner.ModelTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {δ : ℝ}
open GraphBounds
variable {H₀ : Wave → ℝ} {Z₁ : ι → Wave}


lemma scale_norm (hf : rapidWave f) (hg : rapidWave g)
    (he : ∀ z x, ‖g z x‖ ≤ C) : waveNorm (g*f) ≤ C * waveNorm f := by
  apply wave_mono (mul_rapid hg hf) hf
  intro z x
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (he z x) (norm_nonneg _)

lemma prod_gen (hf : rapidWave f) (hg : rapidWave g) (d : Letter) (hd : d ≠ .phase) :
    gen d (f*g) = gen d f * g + f * gen d g := by
  funext z x
  cases d with
  | vertical => exact ((has_dz hf z x).mul (has_dz hg z x)).deriv
  | angle => exact ((has_dx hf z x).mul (has_dx hg z x)).deriv
  | phase => exact (hd rfl).elim

lemma grow_congr (hy : Growth R (fun i => waveNorm (run s (Y i))))
    (he : W =ᶠ[R.l] Y) : Growth R (fun i => waveNorm (run s (W i))) :=
  grow_le hy (Eventually.of_forall fun _ => Quartic.wave_nonneg _)
    (he.mono fun _ hi => by rw [hi])

lemma Jets.product (hy : Jets R Y) (hw : Jets R W) : Jets R (fun i => Y i * W i) := by
  have hr : ∀ᶠ i in R.l, rapidWave (Y i * W i) :=
    (hy.rapid.and hw.rapid).mono fun _ hi => mul_rapid hi.1 hi.2
  refine ⟨hr,fun s => ?_⟩
  clear hr
  induction s using List.reverseRecOn generalizing Y W with
  | nil =>
    obtain ⟨K,hk,he⟩ := hy.uniform
    apply grow_le (hk.mul hw.base R.scale) (Eventually.of_forall fun _ => Quartic.wave_nonneg _)
    filter_upwards [hy.rapid,hw.rapid,he] with i hi hj ht
    exact scale_norm hj hi ht
  | append_singleton s d ih =>
    simp only [Words.append,run]
    by_cases hd : d = .phase
    · subst d
      refine grow_congr (ih (hy.step .phase) hw) (Eventually.of_forall fun i => ?_)
      simp only [gen,← mul_assoc,smul_mul_assoc]
    refine grow_congr (grow_add s
      (((hy.step d).rapid.and hw.rapid).mono fun _ h => mul_rapid h.1 h.2)
      ((hy.rapid.and (hw.step d).rapid).mono fun _ h => mul_rapid h.1 h.2)
      (ih (hy.step d) hw) (ih hy (hw.step d))) ?_
    filter_upwards [hy.rapid,hw.rapid] with i hi hj
    exact prod_gen hi hj d hd

lemma Jets.symbol (hy : Jets R Y) (he : GraphBounds.Symbol R E) :
    Jets R (fun i => asWave (E i) * Y i) := by
  refine ⟨(hy.rapid.and he.1).mono (fun _ hi => hi.2.2 hi.1),fun s => ?_⟩
  induction s using List.reverseRecOn generalizing E Y with
  | nil =>
    obtain ⟨K,hk,hb⟩ := he.2 []
    apply grow_le (hk.mul hy.base R.scale) (Eventually.of_forall fun _ => Quartic.wave_nonneg _)
    filter_upwards [hy.rapid,he.1,hb] with i hi hj ht
    apply wave_mono (hj.2 hi) hi
    intro z x
    simp only [Pi.mul_apply,asWave,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ht (z,x)) (norm_nonneg _)
  | append_singleton s d ih =>
    simp only [Words.append,run]
    refine grow_congr (grow_add s
      ((hy.rapid.and (he.step d).1).mono fun _ h => h.2.2 h.1)
      (((hy.step d).rapid.and he.1).mono fun _ h => h.2.2 h.1)
      (ih hy (he.step d)) (ih (hy.step d) he)) ?_
    filter_upwards [hy.rapid,he.1] with i hi hj
    exact leibniz hj.1 d hi

end Corner.ModelTail
