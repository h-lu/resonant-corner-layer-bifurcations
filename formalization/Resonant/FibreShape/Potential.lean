module
public import Resonant.FibreShape.Kinetic
public import Resonant.ShapePotential.Term
public import Resonant.ShapePotential.Tail
public import Resonant.ShapePotential.Remainder
public import Resonant.ShapePotential.Parity
public import Resonant.ShapePotential.Correction

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapePotential.Term
namespace Corner.ShapePotential
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide ShapeSpeed

def axial_term (B : AxialBlock v P) (n : ℕ) := read (ShapeCut.rad P (B.profile n))

lemma axial_rated_term (B : AxialBlock v P) (D₀ : ShapeSlide.Domain P.I K) (n : ℕ) :
    Rated K false 0 (axial_term B n) :=
  read_rate (n := n+1) D₀ (ShapeCut.growth B.family (by
    simpa only [Nat.cast_add,Nat.cast_one,add_comm] using B.profiles.data n))
end Corner.ShapePotential

-- Fibre-weighted version of Resonant.ShapePotential.Tail
namespace Corner.ShapePotential
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide ShapeSpeed

def axial_total (B : AxialBlock v P) : ShapeOrder.Family := fun q p =>
  ShapeSum.full P B.profile B.θ B.α (q.1,q.2,p)

def axial_rest (B : AxialBlock v P) : ShapeOrder.Family := fun q p =>
  axial_total B q p - ∑ j ∈ Finset.range 3, ShapeCut.sumTerm P B.profile B.θ B.α j q.1 q.2 p.1 p.2

def axial_tail (B : AxialBlock v P) (q : Plane) :=
  ShapeTail.tail P B.profile B.θ B.α q.1 q.2 3

lemma axial_rest_eq (B : AxialBlock v P) (σ : Bool) (q p : Plane) (t : ℝ) :
    axial_rest B (path σ q t) p = axial_tail B q (route σ p t) := by
  cases σ <;> simp [axial_rest,axial_total,path,axial_tail,route,ShapeTail.tail,ShapeTail.finite,
    ShapeTail.term,ShapeTail.logBox]

lemma axial_tail_bound (B : AxialBlock v P) (hr : q.1 ∈ B.K) (hh : q.2 ∈ Ioc (0:ℝ) 1)
    (hp : InBand q.2 p) :
    DifferentiableAt ℝ (axial_tail B q) (0,0,p) ∧ |axial_rest B q p| ≤ q.2^2 ∧
    ‖fderiv ℝ (axial_tail B q) (0,0,p)‖ ≤ q.2^2 := by
  have hz : |p.1| ≤ 8 * Rlog q.2 :=
    le_trans hp (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  obtain ⟨hs,hb⟩ := ShapeTail.axial_estimate B.choice B.profiles B.family B.inside hr hh hz p.2 3
  have ht : q.2 ^ ShapeCut.half 3 = q.2^2 := by
    rw [show ShapeCut.half 3 = ((2:ℕ):ℝ) by norm_num [ShapeCut.half],Real.rpow_natCast]
  have h₁ := hb 0 (by decide)
  have h₂ := hb 1 (by decide)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,ht] at h₁
  rw [norm_iteratedFDeriv_one,ht] at h₂
  have he := axial_rest_eq B true q p 0
  rw [route_zero,basepoint] at he
  rw [he]
  exact ⟨hs.differentiableAt (by simp),h₁,h₂⟩
end Corner.ShapePotential

-- Fibre-weighted version of Resonant.ShapePotential.Remainder
namespace Corner.ShapePotential
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide ShapeSpeed

def axial_logRest (B : AxialBlock v P) (σ : Bool) : ShapeOrder.Family :=
  fun q p => fderiv ℝ (axial_tail B q) (0,0,p) (dir σ)

lemma axial_tail_data (hk : K ⊆ B.K) :
    ∀ᶠ y in tests K, DifferentiableAt ℝ (axial_tail B y.1) (0,0,y.2) ∧
      |axial_rest B y.1 y.2| ≤ y.1.2^2 ∧ ‖fderiv ℝ (axial_tail B y.1) (0,0,y.2)‖ ≤ y.1.2^2 := by
  filter_upwards [inside K,(time K).eventually (Ioc_mem_nhdsGT one_pos)] with y hy ht
  exact axial_tail_bound B (hk hy.1) ht hy.2

lemma axial_rated_rest (hk : K ⊆ B.K) : Rated K false 2 (axial_rest B) := by
  have he : Size K 2 (axial_rest B) := by
    refine ⟨0,1,one_pos,?_⟩
    filter_upwards [axial_tail_data hk] with y hy
    simpa only [one_mul,GroundForm.height,pow_zero,mul_one] using hy.2.1
  apply Rated.build (ShapeOrder.Along.bare he)
  intro σ
  have hs : Size K 2 (axial_logRest B σ) := by
    refine ⟨0,‖dir σ‖+1,by positivity,?_⟩
    filter_upwards [axial_tail_data hk] with y hy
    rw [GroundForm.height,pow_zero,mul_one,mul_comm,← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hy.2.2 (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) (sq_nonneg _))
  refine ⟨_,ShapeOrder.Along.bare hs,?_⟩
  filter_upwards [axial_tail_data hk] with y hy
  have hd := hy.1
  rw [← route_zero σ] at hd
  simp_rw [axial_rest_eq B σ]
  rw [axial_logRest,← route_zero σ]
  exact hd.hasFDerivAt.comp_hasDerivAt 0 (route_deriv σ y.2)

lemma axial_finite_three (B : AxialBlock v P) (K : Set ℝ) :
    Agree K (axial_rest B + (step^2 * axial_term B 2 + step^3 * axial_term B 3))
      (axial_total B - step * axial_term B 1) := by
  have ht := (ShapeTail.cut_one B.choice.toChosen 3).eventually_nhds
  filter_upwards [(time K).eventually (ht.filter_mono nhdsWithin_le_nhds)] with y hy
  filter_upwards [continuousAt_snd.eventually hy] with q hq
  have he (j : ℕ) (hj : j < 3) : B.θ (q.2/B.α j) = 1 := hq j (Finset.mem_range.mpr hj)
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,axial_rest,step,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,ShapeCut.sumTerm,scaledTerm,he 0 (by decide),he 1 (by decide),
    he 2 (by decide),one_mul,pow_one]
  change axial_total B q y.2 - (q.2 * axial_term B 1 q y.2 + q.2^2*axial_term B 2 q y.2 +
      q.2^3*axial_term B 3 q y.2) + _ = _
  ring

theorem axial_beyond (hk : K ⊆ B.K) (D₀ : ShapeSlide.Domain P.I K) :
    Rated K false 2 (axial_total B - step * axial_term B 1) := by
  have h₂ := ((rated_step K false).power 2).mul (axial_rated_term B D₀ 2)
  have h₃ := ((rated_step K false).power 3).mul (axial_rated_term B D₀ 3)
  exact ((axial_rated_rest hk).add (h₂.add (h₃.lower (by decide)))).congr (axial_finite_three B K)
end Corner.ShapePotential

-- Fibre-weighted version of Resonant.ShapePotential.Parity
namespace Corner.ShapePotential
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide ShapeSpeed

lemma axial_zeroth (B : AxialBlock v P) (q p : Plane) :
    axial_term B 0 q p = v.lower (ShapeAngle.radius P q.1 p.2*p.1 / ShapeAngle.radius P q.1 p.2) /
      (ShapeAngle.radius P q.1 p.2)^2 := by
  rw [axial_term,B.profiles.zero]
  exact ShapeODE.leading_value v P ..

lemma axial_even (B : AxialBlock v P) (q p : Plane) :
    axial_term B 0 q (ShapeOrder.flip p) = axial_term B 0 q p := by
  rw [axial_zeroth,axial_zeroth]
  simp only [ShapeOrder.flip,mul_neg,neg_div,B.cal.lower.even _]

lemma axial_center (B : AxialBlock v P) (hq : q.1 ∈ P.I) (p : Plane) :
    slide (ShapeKinetic.radius P ^ 2) q p * axial_term B 0 q p = v.lower p.1 := by
  have ha := ShapeAngle.positive_radius B.family hq p.2
  rw [axial_zeroth,mul_div_cancel_left₀ _ ha.ne']
  exact mul_div_cancel₀ _ (pow_pos ha 2).ne'

lemma axial_odd_first (hr : ρ ∈ B.K) (x : ℝ) :
    Function.Odd (fun z => (B.Y ρ).first z x) := by
  exact B.odd_first (B.inside hr) x

lemma axial_first (hk : K ⊆ interior B.K) (D₀ : ShapeSlide.Domain P.I K) :
    ShapeOrder.Pure K 1 (step * axial_term B 1) := by
  apply ShapeOrder.Pure.exact_odd ((rated_step K false).mul (axial_rated_term B D₀ 1))
  filter_upwards [inside K] with y hy
  filter_upwards [continuousAt_fst.eventually (mem_interior_iff_mem_nhds.mp (hk hy.1))] with q hq
  change q.2 * (B.Y q.1).first y.2.1 y.2.2 +
    1 * (q.2 * (B.Y q.1).first (-y.2.1) y.2.2) = 0
  have he := axial_odd_first hq y.2.2 y.2.1
  dsimp only at he
  rw [he,one_mul,mul_neg,add_neg_cancel]

lemma axial_sum_pure (hk : K ⊆ interior B.K) (D₀ : ShapeSlide.Domain P.I K) :
    ShapeOrder.Pure K 1 (axial_total B) := by
  have he := ShapeOrder.Pure.high (axial_beyond (hk.trans interior_subset) D₀) 1
  simpa only [sub_add_cancel] using he.add (axial_first hk D₀)
end Corner.ShapePotential

-- Fibre-weighted version of Resonant.ShapePotential.Correction
namespace Corner.ShapePotential
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide ShapeSpeed
open ShapeKinetic (width width_reg radius_reg)

lemma axial_potential (hk : K ⊆ interior B.K) (D₀ : ShapeSlide.Domain P.I K) :
    ShapeOrder.Pure K 1 (ShapeKinetic.axial_potential B) := by
  have h₁ := (width_change B.family D₀).mul_even (axial_rated_term B D₀ 0) (axial_even B)
  have h₂ := ShapeSlide.mul D₀ (ShapeKinetic.square (width_reg B.family)) 1 (axial_sum_pure hk D₀)
  have hc := (h₁.add h₂).mul_even (Rated.constant K false 2) (fun _ _ => rfl)
  apply hc.congr
  filter_upwards [inside K] with y hy
  filter_upwards [continuousAt_fst.eventually (B.family.1.mem_nhds (D₀.inside hy.1))] with q hq
  have he : pot (B.Y q.1) q.2 y.2 = 2 * (axial_term B 0 q y.2 + axial_total B q y.2) := rfl
  simp only [ShapeKinetic.axial_potential,he,Pi.add_apply,Pi.mul_apply,ShapeOrder.const]
  rw [← axial_center B hq y.2]
  simp only [slide,Pi.sub_apply,Pi.pow_apply]
  ring

theorem axial_tested (hk : K ⊆ interior B.K) (hc : IsCompact K) (hs : S.L.potential = v.lower) :
    AxialTestedBlock B K S := by
  have D₀ : ShapeSlide.Domain P.I K :=
    ⟨B.family.1,hc,hk.trans (interior_subset.trans B.inside)⟩
  exact ShapeOrder.axial_tested hk (ShapeKinetic.axial_slots D₀ hk hs (axial_potential hk D₀))

theorem axial_uniform (hk : K ⊆ interior B.K) (hc : IsCompact K) (G : Rungs.Ground v S γ) :
    ∃ D > 0, ∃ ε, ShapeSpeed.AxialUniform B K S γ D D ε :=
  axial_apply_tests G hc hk (axial_tested hk hc G.potential)
end Corner.ShapePotential
