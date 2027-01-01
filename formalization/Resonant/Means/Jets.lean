module
public import Resonant.Locality.Tube

@[expose] public noncomputable section
namespace Corner.Means
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {p q u w f g φ ψ : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {H : ℕ → ℝ} {I : ℕ → ℕ}


lemma mean_geometry (hd : Geometry d) (hp : Smooth d.closed p) : Geometry (d.mean p) :=
  ⟨hd.1,hd.2.1,hp,hd.2.2.2⟩

lemma backward (hd : Geometry d) (hD : Label d D) (hr : r < d.r₀)
    (ht : t ∈ Ioo (-d.r₀) 0) (hy : y ∈ d.surface) :
    ∀ᶠ x in 𝓝 (d.atR y t), x ∈ d.closed \ d.tube D (Icc 0 r) := by
  obtain ⟨T⟩ := collar hd
  have he : |t| < d.r₀ := abs_lt.mpr ⟨ht.1,ht.2.trans hd.tube.1⟩
  have hx := T.interior hd hy he
  have hz := T.local_info _ (RefBuild.atR_mem (T := T) hd hy (he.trans T.radius))
  have hc := hz.2.1.continuousAt.tendsto
  rw [(T.inverse _ hy _ (he.trans T.radius)).1] at hc
  filter_upwards [hd.isOpen.mem_nhds hx,hc.eventually (gt_mem_nhds ht.2)] with x hx h
  refine ⟨subset_closure hx,?_⟩
  rintro ⟨z,hz,s,hs,rfl⟩
  have hs' : |s| < T.R := (abs_of_nonneg hs.1).trans_lt (hs.2.trans_lt (hr.trans T.radius))
  rw [(T.inverse _ (hD.1 hz) _ hs').1] at h
  exact hs.1.not_gt h

lemma backward_jet (hd : Geometry d) (hy : y ∈ d.surface) (hf : Smooth d.closed f)
    (hg : Smooth d.closed g)
    (he : ∀ t ∈ Ioo (-d.r₀) 0, f =ᶠ[𝓝 (d.atR y t)] g) (n : ℕ) :
    iteratedFDeriv ℝ n f y = iteratedFDeriv ℝ n g y := by
  have ht : Tendsto (d.atR y) (𝓝[<] 0) (𝓝 y) := by
    unfold Data.atR
    simpa only [zero_smul,add_zero] using
      (tendsto_const_nhds (x := y)).add
        ((show Tendsto (fun t : ℝ => t) (𝓝[<] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := d.normal y)))
  have ht' := ((hf _ hy.1).continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp ht
  have ht'' := ((hg _ hy.1).continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp ht
  refine tendsto_nhds_unique ht' (ht''.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hd.tube.1)] with t ht
  exact ((he t ht).iteratedFDeriv ℝ n).eq_of_nhds.symm

theorem jets (hd : Geometry d) (hD : Label d D) (hr : r < d.r₀)
    (hp : p ∈ CollarMeans d D r) :
    JetEq d.surface p d.p ∧ JetEq D (Lap d.p) (Lap p) := by
  have he (y) (hy : y ∈ d.surface) (t) (ht : t ∈ Ioo (-d.r₀) 0) :
      p =ᶠ[𝓝 (d.atR y t)] d.p := (backward hd hD hr ht hy).mono fun _ hx => hp.2 hx
  exact ⟨fun y hy => backward_jet hd hy hp.1 hd.mean_smooth (he y hy),
    fun y hy => backward_jet hd (hD.1 hy) (RefBuild.lap_smooth hd.mean_smooth)
      (RefBuild.lap_smooth hp.1) fun t ht =>
        InnerProductSpace.laplacian_congr_nhds (he _ (hD.1 hy) _ ht).symm⟩

end Corner.Means
