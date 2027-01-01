module
public import Resonant.Concentration.Center
public import Resonant.Concentration.Move
public import Resonant.Virial.Estimate
public import Resonant.Counting.Mass

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}
open Physical Counting
variable {c A B : ℝ}
open Outside Virial RefBuild
variable {T : Collar d} {v : Normal} {D : Set (E N)}

lemma side_measurable (hd : Geometry d) (T : Collar d) (h : ℝ) (hf : ClassicalField d φ) :
    Measurable (side T h φ) := by
  have hp : ContinuousOn (gradient T.ρ) (band d) :=
    fun _ hx => (normal_reg' (band_region T hx)).continuousAt.continuousWithinAt
  have hg := (grad hf).mono (show band d ⊆ d.closed from fun _ hx => hx.1)
  have ht : ContinuousOn (tangent T φ) (band d) := hg.sub ((hp.inner (𝕜 := ℝ) hg).smul hp)
  have hw : ContinuousOn (fun x => h^2 * ‖tangent T φ x‖^2) (band d) :=
    continuousOn_const.mul (ht.norm.pow 2)
  exact hw.measurable_piecewise (continuousOn_const (c := (0:ℝ))) (band_compact hd).measurableSet

def noise (g : Field N) (h : ℝ) := 2 * (∫ z : E N, kernel z) * (∫ y, g y) + h

structure Picked (d : Data N) (T : Collar d) (M R L h : ℝ) (φ : Field N) (x : E N) : Prop where
  mem : x ∈ d.closed
  value : φ x ≠ 0
  gap : |d.q x / h| ≤ R
  growth : Growth d h φ M x
  local_bound : Quiet (side T h φ) φ h (L * noise (side T h φ) h) x

lemma pick (hd : Geometry d) (T : Collar d) (hu : Reference v d D U) :
    ∃ M > 0, ∃ R > 0, ∃ L > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a ≤ 1, ∀ φ, Mode d h (U h) a φ →
      ∃ x, Picked d T M R L h φ x := by
  obtain ⟨c,hc,C,hC,hb⟩ := lower hd hu.1 hu.2.2.1
  obtain ⟨A,hA,ha,_⟩ := local_parameters hc hC
  obtain ⟨_,_,r,hr,he⟩ := core_estimate hd hA
  obtain ⟨L,hL,M,hM,R,hR,ht⟩ := choose_center hd (half_pos hr)
  have hk := cost_pos N 1
  refine ⟨M,hM,(R+C)/c,by positivity,(cost N 1*L)^2,by positivity,?_⟩
  filter_upwards [hb,he,Ioo_mem_nhdsGT (half_pos hr)] with h p he hr' a ha' φ hm
  have hi : core d A h ⊆ d.Ω := fun x hx => he.2 x hx (mem_closedBall_self hr.le)
  let g := side T h φ
  have hg : Integrable g := side_int hd T h hm.1
  have hn : ∀ x, 0 ≤ g x := side_nonneg T h φ
  have hg' : Measurable g := side_measurable hd T h hm.1
  have hε : 0 < noise g h := by
    have hp := p.pos
    have h₀ : (0:ℝ) ≤ (∫ z : E N, kernel z) := integral_nonneg fun _ => (kernel_pos _).le
    have h₁ : 0 ≤ ∫ z, g z := integral_nonneg hn
    unfold noise; positivity
  obtain ⟨y,hy,hv,hi',hl⟩ := select hg hg' hn (compact_core hd).measurableSet
    ((int hd ((cont hm.1).pow 2)).mono_set hi) (p.core_mass ha' hm ha hi) h hε
    (by unfold noise; linarith [p.pos])
  obtain ⟨x,hx,hv',hq,hg'',hb'⟩ := ht y hy.1 (by rw [mul_div_cancel₀ _ two_ne_zero]; exact he.2 y hy)
    h hr'.2.le U c C p a ha' φ hm hv
  exact ⟨x,hx,hv',gap_le p hx hq,hg'',Quiet.move ⟨hi',hl⟩ hn hg' p.pos hε hb'⟩

end Corner.Concentration
