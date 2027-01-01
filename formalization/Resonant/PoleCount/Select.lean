module
public import Resonant.PoleCount.Data

@[expose] public noncomputable section
namespace Corner.PoleCount
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}

lemma neighbors_at (H₀ : Local G K ε C j) (hx : x ∈ K) (hs : SeparateDegrees v (G.Y x))
    (hn : Neighbors (bad G K ε σ) x) :
    ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt (G.levels x) h n m →
      v.a/8 ≤ (h*m)^2 → |number G σ x h n m| < h^8 →
      ∃ y t, j ≤ n+m ∧ Point G K ε x h n m ∧ Point G K ε y t n m ∧
        |number G σ y t n m| < t^8 ∧ h^8 ≤ A*|y-x| ∧ |y-x| ≤ A*h^5 := by
  have ht := G.torus (interior_subset (H₀.inside hx))
  obtain ⟨S,D₀⟩ := PoleGap.setting (H₀.inside hx) hs
  have hp : 0 < x := by rw [← ht.2.2.1]; exact ht.1.1
  have ha := G.cal.a_pos
  obtain ⟨a,ha',B,hB,hb⟩ := Azimuth.bounds ha D₀.smooth.1 D₀.torus D₀.waves
  obtain ⟨q,hq⟩ := exists_nat_gt (max x (B / Real.sqrt (v.a/8)))
  rw [max_lt_iff] at hq
  have hq' : 0 < q := by exact_mod_cast hp.trans hq.1
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hn q ⟨hp.le,hq.1⟩)
  let A := max (B^8) ((Real.sqrt (v.a/8))⁻¹ ^ 5)
  refine ⟨A,(show 0 < B^8 by positivity).trans_le (le_max_left ..),?_⟩
  filter_upwards [Ioo_mem_nhdsGT H₀.pos,Quartic.centers G.cal D₀.smooth D₀.torus D₀.waves hs,
    Quartic.pair_center G.cal D₀.smooth D₀.torus D₀.waves 8,hb,
    Azimuth.many (L := G.levels x) ha' B j,PoleGap.many ha k]
    with h hh hd hw he hj hm n m hc ht hu
  have h₁ : Azimuth.Hit (G.levels x) h n m false := (hw n m hc.1 hc.2.2).2 _
  have h₂ := he.upper n m false h₁
  have h₃ : Point G K ε x h n m := ⟨hx,hh,hc,(hd n m hc).1,(hd n m hc).2⟩
  have h₄ := PoleGap.index hh.1 ht
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show n ≤ n+m+1 by omega)) hh.1.le).trans h₂)
      ((div_lt_iff₀ (by positivity)).mp hq.2)
  obtain ⟨y,⟨t,hy,hy'⟩,hl,hr⟩ := hk m (hm m ht) n h₄ ⟨h,h₃,hu⟩
  refine ⟨y,t,hj he n m false h₁,h₃,hy,hy',?_,?_⟩
  · exact (cost_scale hh.1 (PoleGap.upper hh.1 h₂) hq').trans
      (mul_le_mul (le_max_left ..) hr.le (by unfold cost; positivity) (by unfold A; positivity))
  exact hl.trans ((width_scale hq' ha hh.1 ht).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by have := hh.1; positivity)))

lemma choose₂ {p : ι → ℝ → ℝ → Prop} (h : ∀ᶠ i in R.l, ∃ y t, p i y t) :
    ∃ Y T : ι → ℝ, ∀ᶠ i in R.l, p i (Y i) (T i) := by
  choose! Y T hh using (fun i (hi : ∃ y t, p i y t) => hi)
  exact ⟨Y,T,h.mono hh⟩

lemma select (H₀ : Local G K ε C j) (hx : x ∈ K) (hs : SeparateDegrees v (G.Y x))
    (hn : Neighbors (bad G K ε σ) x) (hp : PoleGap.Protected v (G.Y x) (G.levels x))
    (hc : ModeGap.Along R (G.levels x) N D) (ht : ModeGap.Track R v (G.Y x) N D s)
    (h₁ : s = 1/4 ∨ s = 3/4)
    (h₂ : ∀ᶠ i in R.l, |number G σ x (R.h i) (N i) (D i)| < (R.h i)^8) :
    ∃ Y T, Double G K x R N D s σ Y T := by
  have h₃ : v.a/8 < v.a*(1-s) := by rcases h₁ with rfl|rfl <;> linarith [G.cal.a_pos]
  have h₄ := ht.second.eventually (Ici_mem_nhds h₃)
  obtain ⟨A,hA,he⟩ := neighbors_at H₀ hx hs hn
  have ha := (((R.down.eventually he).and hc).and (h₄.and h₂)).mono
    fun i h => h.1.1 _ _ h.1.2 h.2.1 h.2.2
  obtain ⟨Y,T,hY⟩ := choose₂ (R := R) ha
  have hw := ((R.down.eventually hp).and (hc.and h₄)).mono fun _ h => h.1 _ _ h.2.1 h.2.2
  exact ⟨Y,T,hx,hs,h₁,hc,ht,hw,⟨A,hA,hY.mono fun _ h => h.2.2.2.2⟩,
    ⟨ε,C,j,H₀,hY.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩⟩,h₂,hY.mono fun _ h => h.2.2.2.1⟩

end Corner.PoleCount
