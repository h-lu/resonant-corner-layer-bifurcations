module
public import Resonant.Locality.Rate

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


open RankOne

private def collection (B B' : Base N) (F G : Family N) (a L h : ℝ) :=
  {p : ℕ × ℝ × ℝ × Field N × Field N |
    Both B.d B'.d h (F h) (G h) a L p.1 p.2.1 p.2.2.1 ∧
    Mode B.d h (F h) p.2.1 p.2.2.2.1 ∧ Mode B'.d h (G h) p.2.2.1 p.2.2.2.2}

lemma Bridge.simple (H : Bridge v B B' D U V F G S a) (hS : Along R S)
    (ha : a ≤ 1/2) (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f)
    {L : ℝ} (hL : 0 < L) (k : ℕ) (K : ℝ) :
    ∀ᶠ m in R.l, CompareSimple B.d B'.d (band B.d D b) U V (F (R.h m)) (G (R.h m))
      (R.h m) (a/2) L k (R.h m^K) := by
  let A := fun i => collection B B' F G a L (R.h i)
  have H' : Aligned (across R A) v B B' D U V F G S a L
      (fun p => p.2.1) (fun p => p.2.2.1) (fun p => p.2.2.2.1)
      (fun p => p.2.2.2.2.1) (fun p => p.2.2.2.2.2) :=
    ⟨H,hS.across A,ha,hL,over_iff.mpr (Eventually.of_forall fun _ _ hi => hi)⟩
  filter_upwards [over_iff.mp ((H'.agree hf hf' k K).and (H'.speeds hf hf' K)),
    H.select hS ha hL] with m hi hs i p q ho ho' hl hg
  have he := hs i p q ho ho' hl hg
  refine ⟨he.left.simple,he.right.simple,?_⟩
  intro u w hu hw
  exact hi (i,p,q,u,w) ⟨he,hu,hw⟩

def scales (S : Set ℝ) : Regime ℝ :=
  ⟨𝓝[>] 0 ⊓ 𝓟 S,id,tendsto_id.mono_left inf_le_left⟩

lemma scales_along (S : Set ℝ) : Along (scales S) S :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

lemma Bridge.local_spectrum (H : Bridge v B B' D U V F G S a) (ha : a ≤ 1/2) :
    LocalSpectrum S B.d B'.d D U V F G := by
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min B.ok.tube.1 B'.ok.tube.1)
  obtain ⟨b,hb,hb'⟩ := exists_between hc
  obtain ⟨f,hf⟩ := cut B.ok H.left.label hb hb' (lt_min_iff.mp hc').1
  have hf' := H.slice hf (lt_min_iff.mp hc').2
  refine ⟨a/2,half_pos H.left.pos,b,⟨hb,hb'.trans hc'⟩,H.link.tube _,?_,?_⟩
  · intro K _
    refine ⟨1,one_pos,?_⟩
    filter_upwards [eventually_inf_principal.mp (H.low_close (scales_along S) ha K)]
      with h hh hs
    rw [one_mul]
    intro i hi
    obtain ⟨p,q,hp,hq,ht⟩ := hh hs i hi
    exact ⟨p,q,hp,hq,fun h => ht (h.trans (half_le_self H.left.pos.le))⟩
  intro L hL k K _
  refine ⟨1,one_pos,?_⟩
  filter_upwards [eventually_inf_principal.mp (H.simple (scales_along S) ha hf hf' hL k K)]
    with h hh hs
  rw [one_mul]
  exact hh hs

end Corner.Locality
