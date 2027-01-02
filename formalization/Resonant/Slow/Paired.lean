module
public import Resonant.Slow.Testing

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
variable {B Z₁ : Coeff N}

lemma reference (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hw : RefBuild.Tube v d D T W) (hp : Preliminary d T W V) :
    Reference v d D V :=
  ⟨hp.smooth,hp.flat,hp.weights hd hw,⟨central T W,hp.expansion hd hl hw⟩,hp.composite hd hv hl hw⟩

theorem paired (hv : Calibrated v) (q : Patch d D T K) (hu : Reference v d D U)
    (hw : RefBuild.Tube v d D T W) (hp : Preliminary d T W V) (hb : SeriesBound T K B)
    (hs : Annulus.Start d U H l Ψ L γ) (n : ℕ) :
    ∃ C > 0, ∀ᶠ i in atTop,
      |Pairing d (Ψ i) (innerSum T.ρ B n (H i))| ≤ C*(H i)^(n+1) := by
  obtain ⟨Y,hy⟩ := formal hv q hw hb
  obtain ⟨c,hc,he⟩ := compare_reference hv q.geo q.label hu (reference hv q.geo q.label hw hp)
  obtain ⟨a,ha,ha'⟩ := hy.approx q hw hp hb hc n
  obtain ⟨b,hh,hb'⟩ := hy.rapid.uniform q n
  obtain ⟨C,hC,hc'⟩ := hs.flat (↑(n+1) : ℝ) (by positivity)
  let R := Real.sqrt (volume.real d.Ω)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨(C*b+a)*R+1,by positivity,?_⟩
  have hH := FiniteMean.center_limit hs.down
  filter_upwards [hH.eventually (ha'.and ((he n).and ((Zoom.smoothN hu.1).and small))),
    hs.mode,hc'] with i hi hm hl
  have hh' := hs.down.1 i
  have he := hi.1 _ hi.2.1
  have h₁ : SupLE d (innerSum T.ρ Y n (H i)) b := by
    intro x _
    simpa using hb' _ ⟨hh',hi.2.2.2.2.le⟩ x trivial
  have ht := projected q.geo hh' hi.2.2.1.1 hm.1 (hy.rapid.classical q n _)
    (hb.smooth q n _).continuous.continuousOn (by positivity) he hh.le h₁
  rw [Real.rpow_natCast] at hl
  refine ht.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right
    hl hh.le) (le_refl (a*H i^(n+1)))) hr) ?_
  calc
    _ = ((C*b+a)*R) * (H i)^(n+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (by positivity)

theorem flat_test (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hs : Annulus.Start d U H l Ψ L γ)
    (M : Annulus.Frame d D ρ) (hc : ContDiff ℝ ∞ χ) (hχ : HasCompactSupport χ) :
    SeqFlat H (fun i => Pairing d (Ψ i) (PulsePrep.fast (H i) (M.second χ (H i)))) := by
  obtain ⟨T,W,V,hw,hp⟩ := preliminary_exists hd hv hl
  have q := patch hd hl T M.inner.stop
  have ht := input_rapid hd M T hc hχ
  have hb := drive_rapid q ht
  intro r _
  obtain ⟨n,hn⟩ := exists_nat_gt r
  obtain ⟨C,hC,he⟩ := paired hv q hu hw hp hb hs (n+2)
  refine ⟨C,hC,?_⟩
  filter_upwards [he,hs.down.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi hh
  have hi' := hs.down.1 i
  rw [drive_lap q ht hi' n,read_input hl] at hi
  have hg : PulsePrep.fast (H i) (M.second χ (H i)) =
      -(H i^2 • Lap (M.second χ (H i))) := by
    ext x
    simp [PulsePrep.fast]
  rw [hg]
  simp only [Pairing,Pi.neg_apply,mul_neg,integral_neg,abs_neg] at hi ⊢
  apply hi.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hi' (le_of_lt hh) (by push_cast; linarith)


end Corner.Slow
