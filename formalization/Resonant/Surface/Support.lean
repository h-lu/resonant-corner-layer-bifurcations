module
public import Resonant.Surface.Form

@[expose] public noncomputable section
namespace Corner.Surface
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}

open scoped ENNReal

lemma tube_null (hd : Geometry d) (T : Collar d) (hs : D ⊆ d.surface) (hm : MeasurableSet D)
    (hz : area N D = 0) : volume (d.tube D (window d)) = 0 := by
  have he := Tube.lintegral hd T hm hs (show MeasurableSet (window d) from measurableSet_Icc)
    (fun _ ht => short T ht) (measurable_const (a := (1:ℝ≥0∞)))
  simpa [Measure.restrict_eq_zero.mpr hz] using he

lemma pos (hd : Geometry d) (hD : Label d D) (hy : y ∈ D)
    {S : Set (E N)} (hs : S ∈ 𝓝 y) : 0 < area N (S ∩ D) := by
  obtain ⟨O,hO,ho,hy'⟩ := _root_.mem_nhds_iff.mp hs
  obtain ⟨T⟩ := collar hd
  have hn : T.π ⁻¹' O ∈ 𝓝 y := (T.reg_base hd (hD.1 hy)).2.continuousAt
    (ho.mem_nhds (by rwa [(T.base hd (hD.1 hy)).2]))
  have hx : y ∈ Locality.band d D (d.r₀/2) := by
    have hp := half_pos hd.tube.1
    exact ⟨y,hy,0,⟨neg_neg_of_pos hp,hp⟩,by simp [Data.atR]⟩
  have he : d.tube (O ∩ D) (window d) ∈ 𝓝 y := by
    filter_upwards [hn,(Locality.band_open hd hD (half_lt_self hd.tube.1)).mem_nhds hx]
      with x hh hm
    obtain ⟨z,hz,t,ht,rfl⟩ := Locality.band_sub (half_le_self hd.tube.1.le) hm
    rw [mem_preimage,(T.inverse z (hD.1 hz) t (short T ht)).2] at hh
    exact ⟨z,⟨hh,hz⟩,t,ht,rfl⟩
  apply lt_of_lt_of_le _ (measure_mono (inter_subset_inter_left D hO))
  by_contra! hn'
  obtain ⟨B,hB,hb,hyb⟩ := _root_.mem_nhds_iff.mp he
  exact ((hb.measure_pos volume ⟨_,hyb⟩).trans_le (measure_mono hB)).ne'
    (tube_null hd T (inter_subset_right.trans hD.1)
      (ho.measurableSet.inter (Locality.label_compact hd hD).measurableSet) (nonpos_iff_eq_zero.mp hn'))

lemma eq_of_ae {B : Type*} [TopologicalSpace B] [T2Space B] {f g : E N → B}
    (hd : Geometry d) (hD : Label d D) (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (he : f =ᵐ[(area N).restrict D] g) : EqOn f g D := by
  intro y hy
  by_contra hn
  have ht : ∀ᶠ x in 𝓝[D] y, f x ≠ g x := ((hf _ hy).prodMk_nhds (hg _ hy)).eventually
    ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.eventually_mem hn)
  obtain ⟨S,hS,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
  have hn' := ae_iff.mp ((ae_restrict_iff' (Locality.label_compact hd hD).measurableSet).mp he)
  refine (pos hd hD hy hS).ne' (measure_mono_null ?_ hn')
  exact fun x hx he' => hs hx (he' hx.2)

end Corner.Surface
