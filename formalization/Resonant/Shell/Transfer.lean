module
public import Resonant.Shell.Even

@[expose] public noncomputable section
namespace Corner.Shell
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Physical Nonlinear Folds Reduce Away Crossing Isolate RankOne Locality
variable {B B' : Base N} {D : Set (E N)} {J : ℕ → ℕ} {P Q : ℝ}

lemma shifted (m j : ℕ) : degree m + 2*j = degree (m+j) := by unfold degree; omega

theorem zonal_transfer (hv : Calibrated v) (hN : 2 ≤ N) :
    ZonalTransfer v N k I χ := by
  intro U R H hw d hd hj V hV
  obtain ⟨c,C,ht⟩ := even_tail hw
  obtain ⟨hi,hc⟩ := transfer_center (L := scale k) (A := exponent N)
    hv (linked hN hw hd hj hV) ht.down ht.gap (by positivity)
    (by unfold scale; linarith) (by unfold exponent; linarith) (by unfold exponent; positivity)
    ht.central
  have ha : 0 < Real.sqrt v.a := Real.sqrt_pos.mpr hv.2.2.2.2.1
  have hb := degree_strict.tendsto_atTop.eventually (comparable hN ha C)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.close.and (ht.central.and (hc.and hb)))
  refine ⟨degree m,pos_degree m,even_degree m,?_⟩
  dsimp only
  simp_rw [shifted]
  have hs : StrictMono (fun i : ℕ => m+i) := fun i j hij => Nat.add_lt_add_left hij _
  have ht' := sub_isolated hi hs
  refine ⟨⟨degree_strict.comp hs,fun _ => ⟨pos_degree _,even_degree _⟩,
      Real.sqrt v.a/4,by positivity,2*Real.sqrt v.a,by positivity,fun j => ?_⟩,
    ht',fun j => ?_,⟨C,ht.upper,fun j => (hm _ (Nat.le_add_right m j)).1⟩,
    fun _ hx => jet_alpha hj hx⟩
  · have he := hm _ (Nat.le_add_right m j)
    exact he.2.2.2 _ he.1
  · have he := hm _ (Nat.le_add_right m j)
    exact ⟨he.2.1.1,he.2.2.1⟩

end Corner.Shell
