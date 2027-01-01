module
public import Resonant.NormalODE.Scalar

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N i j k l : ℕ} {d : Data N} {y : E N} {g : Field N}
variable {O K : Set (E N × ℝ)} {F : E N × ℝ → Line} {v : Normal}
    {D : Set (E N)} {f : Bundle N} {m : ℤ} {a : TailSeries N} {s : ℝ}


structure PhysicalData (v : Normal) (d : Data N) (D : Set (E N)) : Prop where
  compact : IsCompact d.surface
  slope : ∀ y ∈ d.surface, ContDiffAt ℝ ∞ d.κ y ∧ 0 < d.κ y
  law : Homogeneous d
  label : ∀ y ∈ d.surface, W₀ v d D y = fun s =>
    (d.κ y)^(2/3:ℝ) * (if y ∈ D then v.lower else v.upper) ((d.κ y)^(1/3:ℝ)*s)
  incl : D ⊆ d.surface

def slopeField (d : Data N) (z : E N × ℝ) := d.κ z.1

lemma PhysicalData.specialize (h : PhysicalData v d D) (hp : SmoothNormalParameters v d D)
    (ho : IsOpen O) : ParamInverse v d D O (slopeField d) :=
  hp ℝ O ho _ fun z hz =>
    ⟨((h.slope _ hz.2).1.comp (f := Prod.fst) z contDiffAt_fst),(h.slope _ hz.2).2⟩

lemma PhysicalData.normal (h : PhysicalData v d D) (hp : SmoothNormalParameters v d D) :
    NormalInverse v d D := by
  intro f hf m a ha
  obtain ⟨U,B,hu,hr,he⟩ := (h.specialize hp isOpen_univ).1 _ _ _
    (spread_tails h.law hf ha)
  have hs y (hy : y ∈ d.surface) := he (y,0) ⟨mem_univ _,hy⟩
  refine ⟨slice0 U,⟨slice_smooth hu.1,fun y hy => ?_⟩,?_,⟨at0 B,slice_tails h.compact hu,?_⟩,?_⟩
  · rw [h.label y hy]
    exact (hs y hy).1.2
  · intro y hy w hw hw' hW
    rw [h.label y hy] at hW
    exact (hs y hy).2.1 w ⟨hw,hw',hW⟩
  · exact fun σ hσ k y hy => (hs y hy).2.2 σ hσ k
  exact fun hr' => slice_rapid h.compact (hr (spread_rapid h.law hf hr'))

lemma PhysicalData.direct (h : PhysicalData v d D) (hp : SmoothNormalParameters v d D)
    (ho : IsOpen O) (hk : K ⊆ overSurface d O) (hc : IsCompact K)
    (hn : ∀ z ∈ K, ¬ ∃ w, LineMode (W₀ v d D z.1) (-z.2) w)
    {F : ℝ → Bundle N} (hf : BundleRapid d O F) :
    ∃ V ⊆ O, IsOpen V ∧ K ⊆ overSurface d V ∧ ∃ Y, BundleRapid d V Y ∧
      ∀ z ∈ overSurface d V,
        let eqn := fun u => ShiftedSolve (W₀ v d D z.1) (F z.2 z.1) u z.2
        eqn (Y z.2 z.1) ∧ ∀ w, eqn w → w = Y z.2 z.1 := by
  obtain ⟨V,hs,hv,hK,U,hu,he⟩ := (h.specialize hp ho).2.1 Prod.snd
    (fun _ _ => contDiffAt_snd) K hk hc (fun z hz => by
      have ht := hn z hz
      rw [h.label _ (hk hz).2] at ht
      exact ht) _ (bundle_to_local h.law hf)
  refine ⟨V,hs,hv,hK,_,local_to_bundle hu,fun z hz => ?_⟩
  rw [h.label _ hz.2]
  exact he z hz

lemma rapid_mem {π : E N → E N} (h : TubeFacts d D π) (hl : Homogeneous d)
    (hf : BundleSmooth d f) (hr : Rapid d f) (hy : y ∈ d.surface) : MemLp (f y) 2 volume := by
  obtain ⟨P,hP⟩ := h.lift (isOpen_univ : IsOpen (univ : Set (E N × ℝ)))
  have hz : (y,(0:ℝ)) ∈ overSurface d univ := ⟨mem_univ _,hy⟩
  have hh := ((hP.schwartz (spread_rapid hl hf hr)) (-1)).bound.mem (hP.trace hz)
  rw [Function.comp_apply,hP.fixed hz] at hh
  exact hh

lemma fiber_mem (hv : Calibrated v) (hy : 0 < d.κ y) : MemLp (fiber v d y) 2 volume := by
  have hp := Real.rpow_pos_of_pos hy (1/3:ℝ)
  have hm := (memLp_two_iff_integrable_sq
    (push_smooth _ hv.mode.1).continuous.aestronglyMeasurable).mpr
      (push_sq hp hv.mode.2.1)
  exact hm.const_mul _


lemma PhysicalData.shifted {π : E N → E N} (h : PhysicalData v d D)
    (hv : Calibrated v) (ht : TubeFacts d D π) (hp : SmoothNormalParameters v d D) :
    ShiftedInverse v d D := by
  refine ⟨fun _ ho _ hk hc hn _ hf => h.direct hp ho hk hc hn hf,?_⟩
  intro f hf hr horth
  have he (z : E N × ℝ) (hz : z ∈ overSurface d univ) (hD : z.1 ∈ D) :
      OrthogonalLine (fiber v d z.1) (spread f z) :=
    ⟨(rapid_mem ht h.law hf hr hz.2).integrable_mul (fiber_mem hv (h.slope _ hz.2).2),
      horth _ hD⟩
  obtain ⟨U,hu,hsol⟩ := (h.specialize hp isOpen_univ).2.2 _ (spread_rapid h.law hf hr) he
  refine ⟨_,slice_smooth hu.1,slice_rapid h.compact hu,fun y hy => ?_⟩
  rw [h.label _ (h.incl hy)]
  exact hsol (y,0) ⟨mem_univ _,h.incl hy⟩ hy

lemma physical_inverse {π : E N → E N} (h : PhysicalData v d D) (hv : Calibrated v)
    (ht : TubeFacts d D π) (hr : Roots) :
    NormalInverse v d D ∧ ShiftedInverse v d D ∧ SmoothNormalParameters v d D := by
  have hp := ht.solve hr hv
  exact ⟨h.normal hp,h.shifted hv ht hp,hp⟩

end Corner.NormalODE
