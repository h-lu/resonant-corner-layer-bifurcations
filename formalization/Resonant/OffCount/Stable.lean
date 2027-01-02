module
public import Resonant.OffCount.Compare

@[expose] public noncomputable section
namespace Corner.OffCount
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {A' : Cluster.Spectrum β U t} {G : Band A I n} {G' : Band A' J m}

lemma exterior (ha : 0 < a) : Iio (0:ℝ) \ Icc (-a) a = Iio (-a) := by
  ext x
  simp only [Set.mem_sdiff,mem_Iio,mem_Icc]
  constructor
  · intro hx
    exact lt_of_not_ge (fun h => hx.2 ⟨h,hx.1.le.trans ha.le⟩)
  · intro hx
    exact ⟨by linarith,fun h => hx.not_ge h.1⟩

lemma stable (H : Wide β U c h a k) (hc : 0 < c h) (ha : 0 < a)
    (ht : At B U h) (hs : At B U (timeH h t)) (hd : 0 < c (timeH h t))
    (hr : ratio h (timeH h t) ∈ Icc (3/4) (5/4))
    (hq : ‖change β U h t‖ ≤ a/8)
    (hi : WCount B.d U β.field c h (Iio 0 \ Icc (-a) a) n) :
    WCount B.d U β.field c (timeH h t) (Iio 0 \ Icc (-a) a) n := by
  rw [exterior ha] at hi ⊢
  obtain ⟨A⟩ := Cluster.spectrum β ht.pos ht.field
  obtain ⟨A'⟩ := Cluster.spectrum β hs.pos hs.field
  obtain ⟨G⟩ := band_of_count A bddAbove_Iio hc hi
  obtain ⟨G'⟩ := band A' (bddAbove_Iio (a := -a))
  have he := shift_time β ht hs
  rw [← A.ref_eq ht,← A'.ref_eq hs] at he
  rw [equality H hc ha he hr hq G G']
  exact G'.count hd

lemma motion (E : Setting β U c)
    (hh : ∀ᶠ i in R.l, Wide β U c (R.h i) (radius R L i) k) :
    ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∃ off : ℕ, ∀ t : ℝ, |t| ≤ R.h i ^ p →
      WCount B.d U β.field c (timeH (R.h i) t) (Iio 0 \ around R L i) off := by
  have ht := flat_zero (narrow_var R)
  have hr := (ratio_limit ht).eventually (Icc_mem_nhds (by norm_num : (3:ℝ)/4 < 1)
    (by norm_num : (1:ℝ) < 5/4))
  have hq := small (E.change_flat (narrow_var R)) L (by norm_num : (0:ℝ)<1/8)
  have he := narrow_iff.mp ((E.clock ht).and ((E.positive (Isolate.move ht)).and (hr.and hq)))
  filter_upwards [he] with p hp
  filter_upwards [boxes_iff.mp hp,hh,R.pos,E.regular R,E.positive R] with i hi h hp hg hc
  obtain ⟨A⟩ := Cluster.spectrum β hg.pos hg.field
  have ha : 0 < radius R L i := Real.rpow_pos_of_pos hp L
  refine ⟨(A.val ⁻¹' (Iio 0 \ around R L i)).ncard,fun t ht' => ?_⟩
  obtain ⟨hs,hd,hr',hq'⟩ := hi t ht'
  apply stable h hc ha hg hs hd hr' _ (A.count (bddAbove_Iio.mono sdiff_subset) hc)
  rw [one_div,inv_mul_eq_div] at hq'
  exact hq'.le

end Corner.OffCount
