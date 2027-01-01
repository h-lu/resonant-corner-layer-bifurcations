module
public import Resonant.RadialCost.Split

@[expose] public noncomputable section
namespace Corner.TubeCost
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}
open RayMoment (Row connection)
open TangentCost (trial)
variable {Q : ℝ} {F₀ : E N → Line}
open SliceForm (slice weighted_cont weak_cont decompose band_eq)
open RadialCost (potential diagonal radial)
open TangentCost (actual)

structure Params where
  K : ℝ
  M : ℝ
  R : ℝ
  A : ℝ
  δ : ℝ
  hk : 1 ≤ K
  hm : 0 < M
  hr : 0 < R
  ha : 0 < A
  hd : 0 < δ

namespace Params
variable (P : Params)

def gap := min P.δ 1
def direct := P.R + (P.A+1)*P.K
def left := TangentCost.low P.K (P.δ/2)
def right (d : Data N) := TangentCost.high d P.K
def below := 8*P.M/P.δ + 2*(P.direct + P.left*(2*P.A + 2))
def above (d : Data N) := P.direct + P.right d * (2*P.A + 2)

lemma gap_pos : 0 < P.gap := lt_min P.hd one_pos
lemma positive : 0 < P.K := zero_lt_one.trans_le P.hk
lemma left_pos : 0 < P.left := by
  have := P.positive
  have := P.hd
  unfold left TangentCost.low
  positivity
lemma right_pos (d : Data N) : 0 < P.right d := by
  have := P.positive
  unfold right TangentCost.high
  positivity
lemma direct_pos : 0 < P.direct := by
  have := P.positive
  have := P.hr
  have := P.ha
  unfold direct
  positivity
lemma below_pos : 0 < P.below := by
  have := P.direct_pos
  have := P.left_pos
  have := P.hm
  have := P.hd
  have := P.ha
  unfold below
  positivity
lemma above_pos (d : Data N) : 0 < P.above d := by
  have := P.direct_pos
  have := P.right_pos d
  have := P.ha
  unfold above
  positivity
end Params

structure Ready (P : Params) (v : Normal) (T : Collar d) (D : Set (E N)) (U : Family N)
    (W : Coeff N) (χ : Line) (h : ℝ) : Prop where
  cal : Calibrated v
  geom : Geometry d
  label : Label d D
  cut : Cut χ d.r₀
  pos : 0 < h
  setup : ∃ c C, Counting.Lower d U c C h
  outside : ∀ x ∈ d.closed, x ∉ RefBuild.band d → 2 ≤ Z d U h x
  cross : RayForm.Bounds v d D U χ P.M h
  coerce : Coercive v d D U χ P.δ h
  row : ∀ y ∈ d.surface, Row v T χ P.K h y
  bounded : ∀ y ∈ D, |potential v d W h y| ≤ P.A
  diag : ∀ y ∈ D, |diagonal v d U χ h y - potential v d W h y| ≤ P.R*h^2

lemma ready (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hu : Reference v d D U) (hw : Expansion v d D U W) :
    ∃ (P : Params) (χ : Line), ∀ᶠ h in 𝓝[>] (0:ℝ), Ready P v T D U W χ h := by
  obtain ⟨χ,a,hc,he⟩ := RayMoment.even_cut hd
  obtain ⟨K,hK,h₁⟩ := RayMoment.rows hv hd T hc he
  obtain ⟨M,hM,h₂⟩ := RayForm.bounds hv hd hl hu hc
  obtain ⟨R,hR,h₃⟩ := RadialCost.diagonal_estimate hv hd hl hu hw hc
  obtain ⟨A,hA,h₄⟩ := RadialCost.pot_bound hv hd hl hu hw
  obtain ⟨δ,hδ,h₅⟩ := coercivity hv hd hl hu hc
  obtain ⟨c,hc',C,_,h₆⟩ := Counting.lower hd hu.1 hu.2.2.1
  obtain ⟨B,hb⟩ := Virial.bounds hd T
  have ht : Tendsto (fun h => h*(B*(C+2))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).mul_const (B*(C+2))
  refine ⟨⟨K,M,R,A,δ,hK,hM,hR,hA,hδ⟩,χ,?_⟩
  filter_upwards [h₁,h₂,h₃,h₅,h₆,ht.eventually (ge_mem_nhds hc'),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)] with h h₁ h₂ h₃ h₅ h₆ h₇ h₈
  exact ⟨hv,hd,hl,hc.cut,h₆.pos,⟨_,_,h₆⟩,fun _ hx ho =>
    SliceForm.exterior_potential h₆ hb h₇ hx ho,h₂,h₅,h₁,h₄ h ⟨h₆.pos.le,h₈⟩,h₃⟩

end Corner.TubeCost
