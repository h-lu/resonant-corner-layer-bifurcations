module
public import Resonant.ShapeRemainder.Orders

@[expose] public noncomputable section
namespace Corner.ShapeRemainder
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (Ready)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : Block v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}

open ShapeOrbit (tilt moving observe poly)

abbrev Params := Plane × ℝ

def base (ρ h : ℝ) (n : ℕ) : Params := ((ρ,momentum ρ h n), step ρ n)

def region (K : Set ℝ) (v : Normal) (γ : ℝ) : Set Params :=
  (K ×ˢ Icc 0 (ceiling v γ)) ×ˢ Icc 0 1

def box (K : Set ℝ) (v : Normal) (γ : ℝ) : Set (Params × Hub) :=
  (region K v γ ×ˢ closedBall 0 1) ∩ {x | (tilt x.1.1 x.2.1).1 ∈ K}

lemma region_compact (hc : IsCompact K) : IsCompact (region K v γ) :=
  (hc.prod isCompact_Icc).prod isCompact_Icc

lemma box_compact (hc : IsCompact K) : IsCompact (box K v γ) := by
  have ht : Continuous (fun x : Params × Hub => (tilt x.1.1 x.2.1).1) := by
    unfold tilt; fun_prop
  exact ((region_compact hc).prod (isCompact_closedBall _ _)).inter_right
    (hc.isClosed.preimage ht)

lemma base_in (H : Ready B K S γ C ε) (J : Zone v K γ d R N M) :
    ∀ᶠ i in R.l, base (d i) (R.h i) (N i) ∈ region K v γ := by
  filter_upwards [J.shape,J.k_pos H,J.k_le,J.pos H,J.nonzero,
    (J.step_zero H).eventually (ge_mem_nhds one_pos)] with i hr hp hk hv hn ht
  exact ⟨⟨hr,hp.le,hk⟩,(step_pos hv hn).le,ht⟩

lemma member (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : Ready B K S γ C ε) (hw : JetPull.Near R (fun _ => 0) w) :
    ∀ᶠ i in R.l, (base (d i) (R.h i) (N i),w i) ∈ box K v γ := by
  filter_upwards [base_in H (J.zone (hi.trans interior_subset) H.ground.pos),
    (zero_of_near hw).eventually (closedBall_mem_nhds _ one_pos),
    (J.shifted hk hi H.ground.pos (zero_of_near hw)).shape] with i ha hb hc
  exact ⟨⟨ha,hb⟩,hc⟩

def approx (U : ShapeAmp.Terms) (d : ι → ℝ) (R : Regime ι) (N : ι → ℕ)
    (i : ℕ × ι) : Plane → Wave :=
  poly U (ShapeSelect.length i.1) (base (d i.2) (R.h i.2) (N i.2)).1
    (base (d i.2) (R.h i.2) (N i.2)).2

end Corner.ShapeRemainder
