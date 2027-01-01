module
public import Resonant.Meridian.Separated

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}


def mode (S : Scale) (q : Index) := lift S (test S.L q)

lemma J_mode (S : Scale) (q : Index) : J S.A (mode S q) = vector S.L q := rfl

lemma linked.pairing {w₁ : H} (hu : linked A y w₀) (hv : linked A y' w₁) :
    ⟪w₀,y'⟫_ℂ = ⟪y,w₁⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with p hi hj
  rw [hi,hj,RCLike.inner_apply',RCLike.inner_apply']
  change star ((A p.1:ℂ) * _) * _ = star _ * _
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal,mul_assoc]

lemma diagonal (S : Scale) (q : Index) (u : graph S.A) :
    ⟪mode S q,u⟫_ℂ = (level S q:ℂ)*⟪vector S.L q,J S.A u⟫_ℂ := by
  let f := basisFn S.L q
  let v := mode S q
  have hf : rapidWave f := test S.L q
  have hv : Represents v (waveJet f) := lifted S hf
  have hw : linked S.A (B S.A v)
      (((level S q:ℂ)-1) • vector S.L q + rep (dz (dz f)) + rep (dx (dx f))) := by
    apply link hv.weight
    change Rep _ (times S.A (times S.A (basisFn S.L q)))
    rw [equation]
    exact (((vector_rep S.L q).smul _).add (read (mem (dz_rapid (dz_rapid hf))))).add
      (read (mem (dx_rapid (dx_rapid hf))))
  have hz := (weak_graph u (dz_rapid hf)).1
  have hx := (weak_graph u (dx_rapid hf)).2
  rw [graph_inner,← hw.pairing (link_graph u),inner_add_left,inner_add_left,inner_smul_left,
    map_sub,Complex.conj_ofReal,map_one]
  change ⟪vector S.L q,J S.A u⟫_ℂ + ⟪rep (dz f),Z S.A u⟫_ℂ + ⟪rep (dx f),X S.A u⟫_ℂ + _ = _
  linear_combination hz + hx

lemma mode_inner (S : Scale) (q r : Index) : ⟪mode S q,mode S r⟫_ℂ =
    if q = r then ((level S q * period:ℝ):ℂ) else 0 := by
  rw [diagonal,J_mode,vector_inner,Complex.ofReal_mul]
  split_ifs <;> simp

lemma vector_norm (L : Ladder) (q : Index) : ‖vector L q‖^2 = period := by
  have he := vector_inner L q q
  rw [ite_eq_left rfl] at he
  exact Complex.ofReal_injective ((Complex.ofReal_pow ..).trans
    ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (vector L q)).symm.trans he))

lemma mode_norm (S : Scale) (q : Index) : ‖mode S q‖^2 = level S q * period := by
  have he := mode_inner S q q
  rw [ite_eq_left rfl] at he
  exact Complex.ofReal_injective ((Complex.ofReal_pow ..).trans
    ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (mode S q)).symm.trans he))

lemma level_ge (S : Scale) (q : Index) : 1 ≤ level S q := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (graph_bounds (mode S q)).1 2
  rw [J_mode,vector_norm,mode_norm] at h
  exact (le_of_mul_le_mul_right (by rwa [one_mul]) positive)

lemma mode_total (S : Scale) {v : graph S.A} (ho : ∀ q, ⟪mode S q,v⟫_ℂ = 0) : v = 0 := by
  apply J_injective S.L S.A
  rw [map_zero]
  apply total S.L
  intro q
  have h := ho q
  rw [diagonal] at h
  exact (mul_eq_zero.mp h).resolve_left
    (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (level_ge S q)).ne')


end Corner.Meridian
