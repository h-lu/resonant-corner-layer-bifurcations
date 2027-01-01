module
public import Resonant.ShapeExpansion.Local

@[expose] public noncomputable section
namespace Corner.ShapeExpansion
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
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeTruncate (remainder)
variable {k J : ℕ}

theorem splitting (H : Ready B K S γ C ε) (hi : I ⊆ interior K) (hc : c ≤ γ/16)
    (r : ℝ) (hr : 0 < r) :
    ∃ b > 0, All B I c (fun ρ h n m =>
      |B.levels ρ h n m true - B.levels ρ h n m false| ≤ b*h^r) := by
  obtain ⟨j,hj⟩ := exists_nat_gt r
  have hp : 0 < j := by exact_mod_cast hr.trans hj
  have he := (core H hi hc).zone (hi.trans interior_subset) H.ground.pos
  refine ⟨2,by norm_num,all ?_⟩
  filter_upwards [ShapeSelect.splitting_order H he hp,(regime B I c).scale] with a ha hs
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hj.le

lemma restrict (H : Ready B K S γ C ε) (hk : IsCompact I) (hi : I ⊆ K) :
    Ready B I S γ C ε :=
  ⟨⟨hk,hi.trans H.inside,H.interval,fun _ hr => H.point _ (hi hr)⟩,H.ground,H.pos,
    fun _ hc _ hr => H.law _ hc _ (hi hr)⟩

theorem bounds (B : Block v P) : ShapeBounds v (interior B.K) B.Y B.levels
    (ShapeFrame.waves B) := by
  intro I hk hi
  obtain ⟨K,hK,h₁,h₂⟩ := exists_compact_between hk isOpen_interior hi
  obtain ⟨S,γ,C,ε,H⟩ := ShapeCount.levels h₂ hK
  obtain ⟨δ,hd,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (pair H hk h₁ le_rfl)
  let e := min ε δ
  have he : 0 < e := lt_min H.interval.positive hd
  have L := (restrict H hk (h₁.trans interior_subset)).shrink he (min_le_left ..)
  have hc : γ/16 ≤ γ/8 := by linarith only [H.ground.pos]
  refine ⟨γ/16,div_pos H.ground.pos (by norm_num),ShapeSpeed.majorant v S γ C C,
    lt_max_of_lt_left one_pos,e,he,L.lip,?_,fun _ hr => L.time hc hr,
    fun _ hh => L.shape hc hh,splitting H h₁ le_rfl,first H hk h₁ le_rfl⟩
  intro ρ hr h hh
  exact ⟨L.law _ hc _ hr _ hh,hb (show h ∈ Ioo 0 δ from ⟨hh.1,
    hh.2.trans_le (min_le_right ..)⟩) ρ hr⟩

end Corner.ShapeExpansion
