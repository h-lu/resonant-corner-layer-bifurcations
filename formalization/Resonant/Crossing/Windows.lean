module
public import Resonant.Crossing.SpeedForm
public import Resonant.Crossing.Passage
public import Resonant.Away.Windows

@[expose] public noncomputable section
namespace Corner.Crossing
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce
variable {B : Base N} {f g φ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V : ℝ → X B}
variable {H τ : ℝ} {v₀ : Normal} {D : Set (E N)}

def Positive (d : Data N) (U : Family N) :=
  ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a, |a| ≤ c → ∀ φ, Mode d h (U h) a φ →
    c ≤ speedForm d U h φ

def Population (d : Data N) (U : Family N) :=
  ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, Count d h (U h) (Iic 1) n →
    (n:ℝ) ≤ C * h^(-((N-1 : ℕ) : ℝ))

lemma rising_levels (B : Base N) (hu : SmoothN B.d U) (hp : Positive B.d U) :
    ∃ ε > 0, Interval B U ε ∧ ∃ c ∈ Ioc (0:ℝ) 1, ∀ i, Rising (level B U i) c ε := by
  obtain ⟨r,hr,hs⟩ := interval B hu
  obtain ⟨c,hc,hv⟩ := hp
  obtain ⟨s,hs',hv⟩ := (nhdsGT_basis 0).mem_iff.mp hv
  have ht : Interval B U (min r s) :=
    fun h hh => hs h ⟨hh.1,hh.2.trans_le (min_le_left ..)⟩
  refine ⟨_,lt_min hr hs',ht,min c 1,⟨lt_min hc zero_lt_one,min_le_right ..⟩,fun i => ?_⟩
  refine ⟨ht.locally i,?_⟩
  filter_upwards [ht.speeds i,ae_restrict_mem measurableSet_Ioo] with h he hh hl
  obtain ⟨_,φ,hφ,he⟩ := he
  rw [he]
  have hk : h ∈ Ioo 0 s := ⟨hh.1,hh.2.trans_le (min_le_right ..)⟩
  exact (min_le_left ..).trans (hv hk _ (hl.trans (min_le_left ..)) φ hφ)

def lossSet (d : Data N) (U : Family N) (H τ : ℝ) :=
  {h ∈ Icc H (2*H) | ∃ l, Level d h (U h) l ∧ |l| ≤ τ}

lemma cover_loss (ht : Interval B U ε) (hc : c ∈ Ioc (0:ℝ) 1)
    (hr : ∀ i, Rising (level B U i) c ε) (hH : 0 < H) (he : 2*H < ε)
    (hτ : τ ∈ Ioo 0 c) (hn : Count B.d H (U H) (Iic 1) n) :
    lossSet B.d U H τ ⊆ ⋃ i ∈ Finset.range n, hit (level B U i) H τ := by
  rintro h ⟨hh,a,hl,ha⟩
  have hh' := Icc_subset_Ioo hH he hh
  have hH' : H ∈ Ioo 0 ε := ⟨hH,by linarith⟩
  obtain ⟨i,rfl⟩ := (ht _ hh').occurs hl
  have hb := (hr i).before hc.1 hτ.2 hH' hh' hh.1 ha
  obtain ⟨_,_,_,_,hcount,_,hi⟩ := (ht _ hH').ordered i
  have hm := hi.trans (count_mono (Iic_subset_Iic.mpr
    (hb.trans (hτ.2.le.trans hc.2))) hcount hn)
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hm,hh,ha⟩

lemma loss_le (ht : Interval B U ε) (hc : c ∈ Ioc (0:ℝ) 1)
    (hr : ∀ i, Rising (level B U i) c ε) (hH : 0 < H) (he : 2*H < ε)
    (hτ : τ ∈ Ioo 0 c) (hn : Count B.d H (U H) (Iic 1) n) :
    volume.real (lossSet B.d U H τ) ≤ n * (8*H*τ/c) := by
  have hsub : (⋃ i ∈ Finset.range n, hit (level B U i) H τ) ⊆ Icc H (2*H) :=
    iUnion₂_subset fun _ _ _ hx => hx.1
  have hm := measureReal_mono (cover_loss ht hc hr hH he hτ hn)
    (μ := volume) (ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono hsub))
  refine (hm.trans (measureReal_biUnion_finset_le _ _)).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => (hr i).length hc.1 hτ hH he))

theorem windows (hd : Geometry d) (hu : SmoothN d U)
    (hp : Positive d U) (hn : Population d U) : Away.WindowBound d U := by
  let B : Base N := ⟨d,hd⟩
  obtain ⟨ε,hε,ht,c,hc,hr⟩ := rising_levels B hu hp
  obtain ⟨C,hC,hb⟩ := hn
  have hc' := hc.1
  refine ⟨c,hc',C*8/c,by positivity,?_⟩
  filter_upwards [hb,Ioo_mem_nhdsGT (half_pos hε)] with H hb hh τ hτ
  have hH := hh.1
  have he : 2*H < ε := by linarith [hh.2]
  have hh' : H ∈ Ioo 0 ε := ⟨hH,by linarith⟩
  have hk := (ht H hh').spectrum.count (bddAbove_Iic (a := (1:ℝ)))
  have hτ' := hτ.1
  refine (loss_le ht hc hr hH he hτ hk).trans
    ((mul_le_mul_of_nonneg_right (hb _ hk) (by positivity)).trans_eq ?_)
  rw [sub_eq_add_neg,Real.rpow_add hH,Real.rpow_one]
  ring

end Corner.Crossing
