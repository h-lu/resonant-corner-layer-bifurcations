module
public import Resonant.MovingJet.Approx

@[expose] public noncomputable section
namespace Corner.MovingJet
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
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open RayEnergy
variable {Φ Φ' : E k → ℝ} {F' : E k → E k}
variable {G : Source ν₀ Y₀ L₁ ψ β U P₃}
open CenterRank
open LevelDrift ReverseTransfer
variable {σ : Bool}
open EndGraph SpatialJet
variable {F₁ : ι → ℝ → Frame B k} {M₁ : ι → ℝ → MatrixR k}
    {Z₁ : ι → E k → E k} {p' : ℝ}
open JetEnergy
variable {P₀ : Cluster.System B k}
open BlockSpeed
variable {W₁ : ℝ → E k → E k} {Q₁ : E k → E k} {d₀ : ℝ}
open RadialJet

structure Potential (Φ : E k → ℝ) (F : E k → E k) (r : ℝ) : Prop where
  smooth : ∀ x, ‖x‖ ≤ r → ContDiffAt ℝ ∞ Φ x
  field : ∀ x, ‖x‖ ≤ r → ContDiffAt ℝ ∞ F x
  grad : ∀ x, ‖x‖ ≤ r → gradient Φ x = F x

lemma Potential.mono (hs : Potential Φ F r) (ht : s ≤ r) : Potential Φ F s :=
  ⟨fun x hx => hs.smooth x (hx.trans ht),fun x hx => hs.field x (hx.trans ht),
    fun x hx => hs.grad x (hx.trans ht)⟩

lemma graph_smooth (H : AtChart β U c h u p I T M a s A₀ t r) (hx : ‖ξ‖ < r) :
    ContDiffAt ℝ ∞ (fun x => graphEnergy B.d U β.field c h (A₀.chart.w t x)) ξ := by
  have hf := (H.presented.real ξ hx).waveR.of_le (show (∞:ℕ∞ω) ≤ ω from le_top)
  have hg : ContDiffAt ℝ ∞ (A₀.chart.G t) ξ :=
    (H.presented.real ξ hx).out.of_le le_top
  have ha := ((Cluster.image β T s).contDiff.contDiffAt.comp _ hg).sub
    ((contDiffAt_const (c := p)).add (hf.pow 2))
  have h₁ := ((pair B).contDiff.contDiffAt.comp ξ hf).clm_apply ha
  have h₂ := (pair B p).contDiff.contDiffAt.comp ξ hf
  have h₃ := ((pair B).contDiff.contDiffAt.comp ξ (hf.pow 2)).clm_apply hf
  apply ((contDiffAt_const (c := s^2)).mul
    (((h₁.div_const 2).add h₂).add (h₃.div_const 3))).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx)] with η hη
  have hc := H.graph hη
  have hw := H.wave hη
  exact integral_energy β H.data.square hw.2 H.data.err
    (action_real hc.pos H.data.reg H.data.base hw.1 hw.2 hc.acts)

lemma potential_aux (C : Controlled β U c R τ S₀ true δ F₁ M₁ d L L₀ A₁) :
    ∀ᶠ i in R.l, Potential (fun x => graphEnergy B.d U β.field c (timeH (R.h i) (τ i))
      ((A₁ i).chart.w (τ i) x)) ((A₁ i).chart.G (τ i)) (R.h i ^ L) := by
  filter_upwards [C.patch.system_near C.setting,C.traced.near,R.pos] with i hs ht hp
  have hv := hs.self_of_nhds
  dsimp only at hv
  have he := C.traced.sys i
  unfold stream at he
  rw [← he] at hv
  have H := ht.self_of_nhds.chart hv
  have hh {x : E k} (hx : ‖x‖ ≤ R.h i ^ L) : ‖x‖ < 3*R.h i^L :=
    by linarith [Real.rpow_pos_of_pos hp L]
  exact ⟨fun _ hx => graph_smooth H (hh hx),
    fun _ hx => (H.presented.real _ (hh hx)).out.of_le le_top,
    fun _ hx => (H.equation (hh hx)).2.2.2.2.1.symm⟩

theorem potential (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) :
    ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ P →
      Potential (EndCriteria.energy B U β (R.h i) t (A₁ i).chart)
        ((A₁ i).chart.G t) (R.h i ^ L) := by
  obtain ⟨_,_,_,_,_,C⟩ := D.control
  exact boxes_iff.mp (potential_aux C)

end Corner.MovingJet
