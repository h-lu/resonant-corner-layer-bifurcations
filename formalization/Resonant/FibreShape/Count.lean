module
public import Resonant.FibreShape.Pair
public import Resonant.PoleCount.Data
public import Resonant.PoleCount.Select
public import Resonant.PoleCount.Reduction

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.PoleCount.Data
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
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}

def axial_number (G : AxialBlock v P) (σ : Bool) (x h : ℝ) (n m : ℕ) :=
  mix σ (ModeProduct.axial_coeffB v (G.Y x) (ShapeFrame.axial_waves G x) h n m)
    (ModeProduct.axial_coeffC v (G.Y x) (ShapeFrame.axial_waves G x) h n m)

structure AxialPoint (G : AxialBlock v P) (K : Set ℝ) (ε : ℝ) (x h : ℝ) (n m : ℕ) : Prop where
  mem : x ∈ K
  small : h ∈ Ioo 0 ε
  center : CenterAt (G.levels x) h n m
  allowed : Quartic.Allowed v (G.Y x) h m
  rapid : rapidWave (ShapeFrame.axial_waves G x h n m)

def axial_bad (G : AxialBlock v P) (K : Set ℝ) (ε : ℝ) (σ : Bool) (m n : ℕ) :=
  {x | ∃ h, AxialPoint G K ε x h n m ∧ |axial_number G σ x h n m| < h^8}

structure AxialLocal (G : AxialBlock v P) (K : Set ℝ) (ε C : ℝ) (j : ℕ) : Prop where
  interval : ShapeInterval P.I K
  inside : K ⊆ interior G.K
  pos : 0 < ε
  bound : 0 < C
  roots : ∀ n m, j ≤ n+m → 0 < n → ∃ H,
    ShapeGraph.Graph v.a K ε C 1 n m (ShapeGraph.mean G.levels n m) H

lemma axial_local_data (hi : ShapeInterval P.I K) (hk : K ⊆ interior G.K) :
    ∃ ε C j, AxialLocal G K ε C j := by
  obtain ⟨ε,hε,C,hC,he⟩ := ShapeExpansion.axial_centers hi hk
  obtain ⟨j,hj⟩ := he 1 one_pos
  refine ⟨ε,C,j,hi,hk,hε,hC,fun n m hn hp => ?_⟩
  obtain ⟨H,hH,_⟩ := (hj n m hn).2 hp
  exact ⟨H,hH⟩

structure AxialDouble (G : AxialBlock v P) (K : Set ℝ) (x : ℝ) (R : Regime ι) (N D : ι → ℕ)
    (s : ℝ) (σ : Bool) (Y T : ι → ℝ) : Prop where
  mem : x ∈ K
  split : SeparateDegrees v (G.Y x)
  pole : s = 1/4 ∨ s = 3/4
  along : ModeGap.Along R (G.levels x) N D
  track : ModeGap.Track R v (G.Y x) N D s
  wide : ∀ᶠ i in R.l, ∀ τ, PoleGap.Wide v (G.Y x) (R.h i) (PoleGap.degree τ (D i))
  dist : ∃ A > 0, ∀ᶠ i in R.l, (R.h i)^8 ≤ A*|Y i-x| ∧ |Y i-x| ≤ A*(R.h i)^5
  graph : ∃ ε C j, AxialLocal G K ε C j ∧ ∀ᶠ i in R.l,
    j ≤ N i + D i ∧ AxialPoint G K ε x (R.h i) (N i) (D i) ∧
    AxialPoint G K ε (Y i) (T i) (N i) (D i)
  first : ∀ᶠ i in R.l, |axial_number G σ x (R.h i) (N i) (D i)| < (R.h i)^8
  second : ∀ᶠ i in R.l, |axial_number G σ (Y i) (T i) (N i) (D i)| < (T i)^8
end Corner.PoleCount

-- Fibre-weighted version of Resonant.PoleCount.Select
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
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}

lemma axial_neighbors_at (H₀ : AxialLocal G K ε C j) (hx : x ∈ K) (hs : SeparateDegrees v (G.Y x))
    (hn : Neighbors (axial_bad G K ε σ) x) :
    ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt (G.levels x) h n m →
      v.a/8 ≤ (h*m)^2 → |axial_number G σ x h n m| < h^8 →
      ∃ y t, j ≤ n+m ∧ AxialPoint G K ε x h n m ∧ AxialPoint G K ε y t n m ∧
        |axial_number G σ y t n m| < t^8 ∧ h^8 ≤ A*|y-x| ∧ |y-x| ≤ A*h^5 := by
  have ht := G.torus (interior_subset (H₀.inside hx))
  obtain ⟨S,D₀⟩ := PoleGap.axial_setting (H₀.inside hx) hs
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
  have h₃ : AxialPoint G K ε x h n m := ⟨hx,hh,hc,(hd n m hc).1,(hd n m hc).2⟩
  have h₄ := PoleGap.index hh.1 ht
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show n ≤ n+m+1 by omega)) hh.1.le).trans h₂)
      ((div_lt_iff₀ (by positivity)).mp hq.2)
  obtain ⟨y,⟨t,hy,hy'⟩,hl,hr⟩ := hk m (hm m ht) n h₄ ⟨h,h₃,hu⟩
  refine ⟨y,t,hj he n m false h₁,h₃,hy,hy',?_,?_⟩
  · exact (cost_scale hh.1 (PoleGap.upper hh.1 h₂) hq').trans
      (mul_le_mul (le_max_left ..) hr.le (by unfold cost; positivity) (by unfold A; positivity))
  exact hl.trans ((width_scale hq' ha hh.1 ht).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by have := hh.1; positivity)))

lemma axial_select (H₀ : AxialLocal G K ε C j) (hx : x ∈ K) (hs : SeparateDegrees v (G.Y x))
    (hn : Neighbors (axial_bad G K ε σ) x) (hp : PoleGap.Protected v (G.Y x) (G.levels x))
    (hc : ModeGap.Along R (G.levels x) N D) (ht : ModeGap.Track R v (G.Y x) N D s)
    (h₁ : s = 1/4 ∨ s = 3/4)
    (h₂ : ∀ᶠ i in R.l, |axial_number G σ x (R.h i) (N i) (D i)| < (R.h i)^8) :
    ∃ Y T, AxialDouble G K x R N D s σ Y T := by
  have h₃ : v.a/8 < v.a*(1-s) := by rcases h₁ with rfl|rfl <;> linarith [G.cal.a_pos]
  have h₄ := ht.second.eventually (Ici_mem_nhds h₃)
  obtain ⟨A,hA,he⟩ := axial_neighbors_at H₀ hx hs hn
  have ha := (((R.down.eventually he).and hc).and (h₄.and h₂)).mono
    fun i h => h.1.1 _ _ h.1.2 h.2.1 h.2.2
  obtain ⟨Y,T,hY⟩ := choose₂ (R := R) ha
  have hw := ((R.down.eventually hp).and (hc.and h₄)).mono fun _ h => h.1 _ _ h.2.1 h.2.2
  exact ⟨Y,T,hx,hs,h₁,hc,ht,hw,⟨A,hA,hY.mono fun _ h => h.2.2.2.2⟩,
    ⟨ε,C,j,H₀,hY.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩⟩,h₂,hY.mono fun _ h => h.2.2.2.1⟩
end Corner.PoleCount

-- Fibre-weighted version of Resonant.PoleCount.Reduction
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
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}

def AxialExcluded (G : AxialBlock v P) (K : Set ℝ) :=
  ∀ (x : ℝ) (R : Regime ℕ) [R.l.NeBot] (N D : ℕ → ℕ) (s : ℝ) (σ : Bool)
    (Y T : ℕ → ℝ), AxialDouble G K x R N D s σ Y T → False

lemma axial_single (H₀ : AxialLocal G K ε C j) (hx : x ∈ K) (hs : SeparateDegrees v (G.Y x))
    (hn : Neighbors (axial_bad G K ε σ) x) (hp : PoleGap.Protected v (G.Y x) (G.levels x))
    (he : AxialExcluded G K)
    {R : Regime ℕ} {N D : ℕ → ℕ}
    (hc : ModeGap.Along R (G.levels x) N D) (ht : ModeGap.Track R v (G.Y x) N D s)
    (h₁ : s = 1/4 ∨ s = 3/4) :
    ∀ᶠ i in R.l, (R.h i)^8 ≤ |axial_number G σ x (R.h i) (N i) (D i)| := by
  by_contra! hh
  obtain ⟨V,hV⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hh)
  have hv : (V:Filter ℕ) ≤ R.l := hV.trans inf_le_left
  let R' : Regime ℕ := ⟨V,R.h,R.down.mono_left hv⟩
  have : R'.l.NeBot := inferInstanceAs (NeBot (V:Filter ℕ))
  have hu : ModeGap.Along R' (G.levels x) N D := hc.filter_mono hv
  obtain ⟨S,H⟩ := PoleGap.axial_setting (H₀.inside hx) hs
  obtain ⟨t,hd⟩ := ModeGap.track H hu ⟨V,rfl⟩
  have hf : t = s := tendsto_nhds_unique (hd.ratio G.cal.a_pos)
    ((ht.ratio G.cal.a_pos).mono_left hv)
  subst t
  obtain ⟨Y,T,hY⟩ := axial_select H₀ hx hs hn hp hu hd h₁
    ((hV.trans inf_le_right) (by simp [R']))
  exact he x R' N D s σ Y T hY

lemma axial_interactions (hi : ShapeInterval P.I K) (hk : K ⊆ interior G.K) (he : AxialExcluded G K) :
    ∀ᵐ x ∂volume, x ∈ K → SeparateDegrees v (G.Y x) →
      AxialInteraction v (G.Y x) (G.levels x) (ShapeFrame.axial_waves G x) := by
  obtain ⟨ε,C,j,h₀⟩ := axial_local_data hi hk
  filter_upwards [PoleGap.axial_protected_ae hi hk,neighbors (axial_bad G K ε true),
    neighbors (axial_bad G K ε false)] with x hp hn₁ hn₂ hx hs
  obtain ⟨S,D₀⟩ := PoleGap.axial_setting (hk hx) hs
  refine ModeSign.axial_interaction D₀ ⟨1,one_pos,?_⟩
  intro R _ N D s hc ht h₁
  have ha := axial_single h₀ hx hs hn₁ (hp hx hs) he hc ht h₁
  have hb := axial_single h₀ hx hs hn₂ (hp hx hs) he hc ht h₁
  filter_upwards [ha,hb] with i hi hj
  rw [ModeSign.Safe,one_mul]
  exact ⟨hi,hj⟩
end Corner.PoleCount
