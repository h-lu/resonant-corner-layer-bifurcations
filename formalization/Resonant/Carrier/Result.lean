module
public import Resonant.Carrier.Transfer

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


lemma residual_mono (hr : Residual v M h a f w) (hh : 0 ≤ h) (he : a ≤ b) :
    Residual v M h b f w :=
  ⟨hr.rapid,hr.pos.trans he,fun u hu => (hr.error u hu).trans
    (mul_le_mul_of_nonneg_right he (Trial.nonneg hh _))⟩

theorem tests (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (ht : Band.Tube v M) (hb : Bstar v M b) :
    ∃ R B C, Tests v M L ψ R B C b := by
  obtain ⟨S,hs⟩ := scale hv.lower
  obtain ⟨G,_,hg⟩ := ht.small hv hm hs
  obtain ⟨R,hR⟩ := ht.stable hv hm
  obtain ⟨p,q,hp,hq,hb,_⟩ := hb
  obtain ⟨U,hU⟩ := response hv le_rfl (by norm_num) hp
  obtain ⟨V,hV⟩ := response hv (by norm_num) (by norm_num) hq
  obtain ⟨A,hA,ha⟩ := family hv hm
  obtain ⟨B,C,hC,hwin⟩ := window hv hm hw
  obtain ⟨D,hd⟩ := three_waves hv hU hV M A B
  obtain ⟨E,hE,he⟩ := replacement_uniform hv hm hC
  let K := (4*|q|+2*|p|)*(4*A*A)*spacingConstant v M
  refine ⟨R,D+E,max (9*G*D+D+E) (K+E*D),hR,?_⟩
  filter_upwards [Strip.valid hm,hg,hwin,he,Trial.small.eventually (ge_mem_nhds zero_lt_one)]
    with h hd' hG hh hE' hr n _ hn s hsn
  obtain ⟨P,hP⟩ := hh n hn
  have h₃ := ha n s P _ hsn hP.locked
  have h₄ := hd hP.aligned h₃
  have hf := force_rapid hd' hP.rapid s
  have h₅ := hE' n P s _ hP.locked hsn hP.rapid hP.norm hP.small
  have hy := hd'.hp
  have hz := rate_pos hy
  have hD := spacing_pos hv hm
  have h₆ := three_pair hv hU hV h₃ hb (mul_pos hD hy).le (spacing_lower hv hm hy hP.locked.lower)
  rw [← mul_assoc] at h₆
  exact ⟨_,residual_mono (h₄.residual hd' hs hG hf h₅) hy.le
    (mul_le_mul_of_nonneg_right (le_max_left ..) hz.le),
    (h₄.bound hy.le).trans (le_add_of_nonneg_right hE.le),
    h₄.source_bound hf hE.le h₅ hr,
    (h₄.pair hy.le hf h₅ h₆ (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hz.le)⟩

theorem one_pair (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (ht : Band.Tube v M) : OnePair v M L ψ := by
  obtain ⟨b,hb,_⟩ := bstar hv hm
  obtain ⟨_,_,_,hs⟩ := tests hv hm hw ht hb
  exact hs.onePair hv hm hw hb


end Corner.Carrier
