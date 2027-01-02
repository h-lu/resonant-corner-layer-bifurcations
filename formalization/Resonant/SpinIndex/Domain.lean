module
public import Resonant.SpinIndex.Jac

@[expose] public noncomputable section
namespace Corner.SpinIndex
open Set Filter Topology MeasureTheory JetPull OrthogonalTube TubeChart
open scoped Classical ContDiff Real RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 470000
open ModeRank (amount grid)
variable {v : Normal} {M : Cylinder} {r i n : ℕ} {d : Data 3} {Γ : Set (E 3)}
  {h x φ ρ a b : ℝ} {U Y : Family 3} {Z : ℝ → ℝ → E 3} {s : E 2}
  {f : Revolution} {g : Placement} {T₀ : Fin r → Cylinder} {P₀ : Feet 3 r}
  {S : Fin r → Levels} {F : Fin r → Traveling}

def square := ChartMeasure.pair ⁻¹' (ChartMeasure.arc ×ˢ ChartMeasure.arc)

lemma mem : s ∈ square ↔ s 0 ∈ Ico 0 period ∧ s 1 ∈ Ico 0 period := Iff.rfl

lemma meas : MeasurableSet square :=
  ChartMeasure.pair.measurable (measurableSet_Ico.prod measurableSet_Ico)

lemma mass : volume.real square = period^2 := by
  rw [Measure.real,square,ChartMeasure.arc,ChartMeasure.pair_pres.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,sub_zero,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal Meridian.positive.le,sq]

lemma domain (H : Layout d Z M) : surface d Z '' square = TubeChart.image Z := by
  apply Subset.antisymm
  · rintro _ ⟨s,_,rfl⟩
    exact ⟨(s 0,s 1),(surface_apply d Z s).symm⟩
  rintro _ ⟨⟨x,φ⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := (H.periodic.1 φ).exists_mem_Ico₀ Meridian.positive x
  obtain ⟨θ,hθ,hf⟩ := (H.periodic.2 y).exists_mem_Ico₀ Meridian.positive φ
  refine ⟨ChartMeasure.pair.symm (y,θ),?_,?_⟩
  · rw [square,mem_preimage,MeasurableEquiv.apply_symm_apply]
    exact ⟨hy,hθ⟩
  rw [surface_apply]
  exact hf.symm.trans he.symm

lemma chart (H : Layout d Z M) (ht : M.toroidal = true) :
    InjOn (surface d Z) square := by
  intro s hs t ht' he
  rw [surface_apply,surface_apply] at he
  obtain ⟨h₁,h₂⟩ := H.unique _ (mem.mp hs).1 _ (mem.mp ht').1 _ (mem.mp hs).2 _ (mem.mp ht').2 he
  exact ChartMeasure.pair.injective (Prod.ext h₁ (h₂ ht))

lemma connected (H : Layout d Z M) : IsConnected (TubeChart.image Z) :=
  isConnected_range H.base.continuous

lemma compact (H : Layout d Z M) : IsCompact (TubeChart.image Z) := by
  have he : Function.uncurry Z '' (Icc 0 period ×ˢ Icc 0 period) = TubeChart.image Z := by
    refine Subset.antisymm (image_subset_range _ _) ?_
    rw [← domain H]
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨(s 0,s 1),⟨Ico_subset_Icc_self (mem.mp hs).1,Ico_subset_Icc_self (mem.mp hs).2⟩,
      (surface_apply d Z s).symm⟩
  rw [← he]
  exact (isCompact_Icc.prod isCompact_Icc).image H.base.continuous

end Corner.SpinIndex
