module
public import Resonant.AngularLimit.Compact

@[expose] public noncomputable section
namespace Corner.AngularLimit
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}
open AngularCut
variable {L₀ R₀ R₁ r₀ r₁ T₀ E₀ : ℝ}
open AngularTest
variable {r₂ : ℝ} {seq : ℕ → ℝ → ℂ}

lemma stays (ht : TendstoUniformlyOn seq d atTop arc) (ha : a ∈ arc)
    (hz : ∀ n, seq n a = 0) : d a = 0 :=
  tendsto_nhds_unique (ht.tendsto_at ha) (by simp only [hz]; exact tendsto_const_nhds)

lemma integrate_limit {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ht : TendstoUniformlyOn seq d atTop arc) (hd : Continuous d)
    (hs : ∀ n, Continuous (seq n)) {T : ℝ × ℂ → Y} (hc : Continuous T) :
    Tendsto (fun n => ∫ x in (0:ℝ)..period, T (x,seq n x)) atTop
      (𝓝 (∫ x in (0:ℝ)..period, T (x,d x))) := by
  apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn (F := fun n x => T (x,seq n x))
  · exact Eventually.of_forall fun n => (hc.comp (continuous_id.prodMk (hs n))).continuousOn
  rw [uIcc_of_le positive.le]
  obtain ⟨R,hR⟩ := (show IsCompact arc from isCompact_Icc).exists_bound_of_continuousOn hd.continuousOn
  have he := ((show IsCompact arc from isCompact_Icc).prod
    (isCompact_closedBall (0:ℂ) (R+1))).uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := Metric.uniformContinuousOn_iff.mp he ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (lt_min hδ one_pos)] with i hi x hx
  have hy := lt_min_iff.mp (hi x hx)
  apply hb (x,d x) ⟨hx,?_⟩ (x,seq i x) ⟨hx,?_⟩
  · simpa only [Prod.dist_eq,dist_self,max_lt_iff] using And.intro hδ hy.1
  · rw [mem_closedBall,dist_zero_right]
    exact (hR x hx).trans (le_add_of_nonneg_right zero_le_one)
  rw [mem_closedBall,dist_zero_right]
  linarith only [(abs_le.mp (abs_norm_sub_norm_le (d x) (seq i x))).1,
    show ‖d x - seq i x‖ < 1 by rw [← dist_eq_norm]; exact hy.2,hR x hx]

lemma test_limit (ht : TendstoUniformlyOn seq d₁ atTop arc) (hc : Continuous d₁)
    (hs : ∀ n, Circular (seq n)) (hd : Circular d) :
    Tendsto (fun n => |AngularCut.test d (seq n)|) atTop (𝓝 |AngularCut.test d d₁|) := by
  have he := integrate_limit ht hc (fun n => (hs n).smooth.continuous)
    (T := fun p => star (deriv (deriv d) p.1) * p.2)
    ((hd.first.first.smooth.continuous.comp continuous_fst).star.mul continuous_snd)
  exact ((Complex.continuous_re.tendsto _).comp he).abs

lemma nonzero {time : ℕ → ℝ} (hh : Tendsto time atTop (𝓝[>] (0:ℝ)))
    (ht : TendstoUniformlyOn seq d atTop arc) (hc : Continuous d)
    (hs : ∀ n, Circular (seq n))
    (hl : ∀ n, 1 - (A*time n)^2 ≤ ∫ x in (0:ℝ)..period, ‖seq n x‖^2) :
    ∃ x ∈ arc, d x ≠ 0 := by
  have he := integrate_limit ht hc (fun n => (hs n).smooth.continuous)
    (T := fun p => ‖p.2‖^2) (continuous_snd.norm.pow 2)
  have hh' := (((tendsto_nhdsWithin_iff.mp hh).1.const_mul A).pow 2).const_sub 1
  have h := le_of_tendsto_of_tendsto hh' he (Eventually.of_forall hl)
  by_contra! hz
  have hv : (∫ x in (0:ℝ)..period, ‖d x‖^2) = 0 := by
    refine Eq.trans (b := ∫ _ in (0:ℝ)..period, (0:ℝ)) ?_ (by simp)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le positive.le]
    exact fun x hx => by simp [hz x hx]
  rw [hv] at h
  norm_num at h

end Corner.AngularLimit
