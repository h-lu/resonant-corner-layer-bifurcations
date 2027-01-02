module
public import Resonant.Zoom.BootError

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



lemma Limited.limit (hc : Limited U c) : ∃ s, Tendsto c U (𝓝 s) := by
  obtain ⟨C,hC⟩ := hc
  obtain ⟨s,_,hs⟩ := cluster (U := U) (a := c) (isCompact_Icc (a := -C) (b := C))
    (hC.mono fun _ hi => abs_le.mp hi)
  exact ⟨s,hs⟩

lemma escape (hc : ¬Limited U c) : Tendsto (fun i => |c i|) U atTop := by
  refine Filter.tendsto_atTop.mpr fun C => ?_
  apply Ultrafilter.frequently_iff_eventually.mp
  exact fun h => hc ⟨C,h.mono fun _ hi => (lt_of_not_ge hi).le⟩

lemma central_scale (hd : Geometry d) (hh : Tendsto h U (𝓝[>] 0))
    (ha : ∀ᶠ i in U, a i ∈ d.closed) (hg : Limited U (fun i => d.q (a i)/h i)) :
    ∃ b y r s, View U d b h y ∧ Tendsto r U (𝓝 s) ∧
      ∀ᶠ i in U, a i = d.atR (b i) (h i*r i) := by
  obtain ⟨y,hy,ht⟩ := cluster hd.compact ha
  have hp : ∀ᶠ i in U, 0 < h i := hh.eventually eventually_mem_nhdsWithin
  have hz := hh.mono_right nhdsWithin_le_nhds
  obtain ⟨g,hg⟩ := hg.limit
  have hq : Tendsto (fun i => d.q (a i)) U (𝓝 0) := by
    have ht' := hg.mul hz
    rw [mul_zero] at ht'
    exact ht'.congr' (hp.mono fun i hi => div_mul_cancel₀ _ hi.ne')
  have hy' : y ∈ d.surface :=
    ⟨hy,tendsto_nhds_unique ((hd.gap_smooth _ hy).continuousAt.tendsto.comp ht) hq⟩
  obtain ⟨T⟩ := collar hd
  let b := T.π ∘ a
  let t := T.ρ ∘ a
  have hT := ht.eventually (T.near hd hy')
  obtain ⟨_,hr,hb,_⟩ := T.local_info y (T.near hd hy').self_of_nhds
  have ht0 : Tendsto t U (𝓝 0) := (T.base hd hy').1 ▸ hr.continuousAt.tendsto.comp ht
  have hb0 : Tendsto b U (𝓝 y) := by
    have hh := hb.continuousAt.tendsto.comp ht
    rw [(T.base hd hy').2] at hh
    exact hh
  have hyb : ∀ᶠ i in U, b i ∈ d.surface := hT.mono fun i hi => (T.local_info _ hi).2.2.2.1
  have hae : ∀ᶠ i in U, a i = d.atR (b i) (t i) :=
    hT.mono fun i hi => (T.local_info _ hi).2.2.2.2.1
  suffices hk : Limited U (fun i => t i / h i) by
    obtain ⟨s,hs⟩ := hk.limit
    refine ⟨b,y,_,s,⟨hyb,hb0,hy',hh⟩,hs,?_⟩
    filter_upwards [hae,hp] with i hi hh
    rwa [mul_div_cancel₀ _ hh.ne']
  by_contra hn
  have he := escape hn
  have hn' : ∀ᶠ i in U, 0 < |t i| := (he.eventually (eventually_gt_atTop 0)).mono
    fun i hi => abs_pos.mpr fun h0 => by simp [h0] at hi
  have V : View U d b (fun i => |t i|) y := ⟨hyb,hb0,hy',tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ht0.abs,hn'⟩⟩
  have hu : ∀ᶠ i in U, abs (t i / |t i|) = 1 := hn'.mono fun i hi => by
    rw [abs_div,abs_abs,div_self hi.ne']
  obtain ⟨s,hs⟩ := (show Limited U (fun i => t i / |t i|) from
    ⟨1,hu.mono fun _ h => h.le⟩).limit
  have h1 : |s| = 1 := tendsto_nhds_unique hs.abs (tendsto_const_nhds.congr' (hu.mono fun _ hi => hi.symm))
  have h2 := (V.gap_jets hd).tend tendsto_id (hs.smul (V.normal hd))
  rw [V.gap_line hd] at h2
  have h0 : d.κ y*s = 0 := by
    have ht' := hg.mul he.inv_tendsto_atTop
    rw [mul_zero] at ht'
    apply tendsto_nhds_unique h2
    apply ht'.congr'
    filter_upwards [hn',hp,hae] with i hi hh ha
    simp only [id_eq,Pi.inv_apply,gap,sample,zoom,abs_div,abs_of_pos hh,← mul_smul,
      mul_div_cancel₀ _ hi.ne',ha,Data.atR,inv_div]
    field_simp
  exact one_ne_zero (h1.symm.trans (by rw [(mul_eq_zero.mp h0).resolve_left (hd.positive _ hy').ne',abs_zero]))


end Corner.Zoom

