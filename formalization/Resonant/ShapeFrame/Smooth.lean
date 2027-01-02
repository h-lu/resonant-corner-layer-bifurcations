module
public import Resonant.ShapeFrame.Recover
public import Resonant.ContourJets.Project

@[expose] public noncomputable section
namespace Corner.ShapeFrame
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Quartic Compass
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : Meridian.H}
open Passage (ix)
open ShapePair (Rim Marks)
variable {V : Revolution} {B : ShapeStrip.Block v V} {ρ δ A : ℝ}
open Away Mixed JetPull
variable {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {R₀ : Regime ι} {p : ι → X} {F G : ι → X → Meridian.H}
  {Q : ι → X → ℝ × ℂ} {q : ℝ × ℂ}

def pairing : Meridian.H →L[ℝ] Meridian.H →L[ℂ] ℂ where
  toFun := innerSL ℂ
  map_add' := fun x y => map_add _ x y
  map_smul' := by
    intro a x
    apply ContinuousLinearMap.ext
    intro y
    change ⟪a • x,y⟫_ℂ = a • ⟪x,y⟫_ℂ
    rw [inner_smul_left_eq_smul]
  cont := (innerSL ℂ).continuous

lemma inner_path (hf : Path R₀ p false n F) (hg : Path R₀ p false n G) :
    Path R₀ p false n (fun i x => ⟪F i x,G i x⟫_ℂ / (period:ℂ)) := by
  simp only [div_eq_mul_inv,mul_comm _ (period:ℂ)⁻¹]
  exact ContourJets.cmul (Run.const R₀ p n (period:ℂ)⁻¹)
    (ContourJets.op (hf.clm pairing) hg)

lemma measure_path (hf : Path R₀ p false n F) (hg : Path R₀ p false n G) :
    Path R₀ p false n (fun i x => measure (F i x) (G i x)) :=
  ((inner_path hf hf).clm Complex.reCLM).prod (inner_path hg hf)

lemma det_smooth : ContDiff ℝ ∞ det := by
  have he : det = fun q : ℝ × ℂ => q.1^2 - ‖q.2‖^2 := by
    ext; rw [det,Complex.normSq_eq_norm_sq]
  rw [he]
  exact (contDiff_fst.pow 2).sub (contDiff_snd.norm_sq ℂ)

def Good (q : ℝ × ℂ) : Prop := 0 < q.1 ∧ 0 < det q

lemma good_open : IsOpen {q | Good q} :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const det_smooth.continuous)

lemma good_one : Good (1,0) := by simp [Good,det]

lemma Good.gap_pos (hq : Good q) : 0 < gap q := Real.sqrt_pos.mpr hq.2
lemma Good.lead_pos (hq : Good q) : 0 < lead q :=
  Real.sqrt_pos.mpr (half_pos (add_pos hq.1 hq.gap_pos))

lemma Good.factors (hq : Good q) :
    ContDiffAt ℝ ∞ (fun q => (gap q : ℂ)⁻¹) q ∧
    ContDiffAt ℝ ∞ (fun q => (lead q : ℂ)) q ∧
    ContDiffAt ℝ ∞ side q := by
  have hg : ContDiffAt ℝ ∞ gap q := det_smooth.contDiffAt.sqrt hq.2.ne'
  have ha : ContDiffAt ℝ ∞ lead q :=
    ((contDiffAt_fst.add hg).div_const 2).sqrt (half_pos (add_pos hq.1 hq.gap_pos)).ne'
  have he : ContDiffAt ℝ ∞ (fun q => (lead q:ℂ)) q :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q ha
  refine ⟨(Complex.ofRealCLM.contDiff.contDiffAt.comp q hg).inv ?_,he,
    ?_⟩
  · exact Complex.ofReal_ne_zero.mpr hq.gap_pos.ne'
  unfold side
  have hh : ContDiffAt ℝ ∞ (fun q => 2 * (lead q:ℂ)) q := contDiffAt_const.mul he
  simp only [div_eq_mul_inv]
  refine contDiffAt_snd.mul (hh.inv ?_)
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hq.lead_pos.ne')

lemma recover_path (hf : Path R₀ p false n F) (hg : Path R₀ p false n G)
    (he : Tendsto (fun i => measure (F i (p i)) (G i (p i))) R₀.l (𝓝 (1,0))) :
    Path R₀ p false n (fun i x => recover (measure (F i x) (G i x)) (F i x) (G i x)) := by
  obtain ⟨ε,hε,hk⟩ := Metric.mem_nhds_iff.mp (good_open.mem_nhds good_one)
  obtain ⟨s,hs,ht⟩ := exists_between hε
  have hd : ∀ q ∈ closedBall ((1,0):ℝ × ℂ) s, Good q :=
    fun _ h => hk (closedBall_subset_ball ht h)
  have hQ := measure_path hf hg
  have hc := isCompact_closedBall ((1,0):ℝ × ℂ) s
  have hb := he.eventually (closedBall_mem_nhds _ hs)
  have aux (f : ℝ × ℂ → ℂ) (hf : ∀ q, Good q → ContDiffAt ℝ ∞ f q) :
      Path R₀ p false n (fun i x => f (measure (F i x) (G i x))) :=
    chain (compact hc (fun q h => hf q (hd _ h)) hb n) hQ
  exact ContourJets.cmul (aux _ (fun _ h => h.factors.1))
    ((ContourJets.cmul (aux _ (fun _ h => h.factors.2.1)) hf).sub
      (ContourJets.cmul (aux _ (fun _ h => h.factors.2.2)) hg))

lemma measure_map (T : Meridian.H →ₗᵢ[ℂ] Meridian.H) (Y Z : Meridian.H) :
    measure (T Y) (T Z) = measure Y Z := by
  rw [measure,T.inner_map_map,T.inner_map_map,measure]

lemma Coordinates.act (D : Coordinates u Y Z a β) (T : Meridian.H →ₗᵢ[ℂ] Meridian.H)
    (hg : Good (measure (T Y) (T Z))) :
    T (rep u) = recover (measure (T Y) (T Z)) (T Y) (T Z) := by
  rw [measure_map] at hg ⊢
  rw [← D.recover_eq hg.gap_pos,recover,map_smul,map_sub,map_smul,map_smul,recover]

lemma oriented_path {U : ι → X → Meridian.H}
    (hf : Path R₀ p false n F) (hg : Path R₀ p false n G)
    (he : Tendsto (fun i => measure (F i (p i)) (G i (p i))) R₀.l (𝓝 (1,0)))
    (hu : ∀ᶠ i in R₀.l, ∀ᶠ x in 𝓝 (p i), Good (measure (F i x) (G i x)) →
      U i x = recover (measure (F i x) (G i x)) (F i x) (G i x)) :
    Path R₀ p false n U := by
  apply (recover_path hf hg he).congr
  filter_upwards [(measure_path hf hg).reg,he.eventually (good_open.mem_nhds good_one),hu]
    with i ha hb hc
  filter_upwards [hc,ha.continuousAt.eventually (good_open.mem_nhds hb)] with x hx hq
  exact hx hq

end Corner.ShapeFrame
