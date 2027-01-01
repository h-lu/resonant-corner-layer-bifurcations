module
public import Resonant.SpinIndex.Area

@[expose] public noncomputable section
namespace Corner.SpinIndex
open Set Filter Topology MeasureTheory JetPull OrthogonalTube TubeChart
open scoped Classical ContDiff Real RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 470000
open ModeRank (amount grid)
variable {v : Normal} {M : Cylinder} {r i n : ℕ} {d : Data 3} {Γ : Set (E 3)}
  {h x φ ρ a b : ℝ} {U Y : Family 3} {Z : ℝ → ℝ → E 3} {s : E 2}
  {f : Revolution} {g : Placement} {T₀ : Fin r → Cylinder} {P₀ : Feet 3 r}
  {S : Fin r → Levels} {F : Fin r → Traveling}

lemma sum (hv : Calibrated v) (hd : Geometry d) (hp : Pieces d Γ P₀)
    (hl : ∀ i, Layout d (P₀ i) (T₀ i)) (ht : ∀ i, (T₀ i).toroidal = true)
    (hw : ∀ i, Waves v (T₀ i) (S i) (F i)) :
    ∃ C ≥ 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      |(amount T₀ S h (Iio 0):ℝ) - leading v d Γ h| ≤ C/h := by
  choose C hc he using fun i => GridArea.planar hv (hl i).model (ht i) (hw i)
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => (hc i).le), ?_⟩
  filter_upwards [eventually_all.mpr he] with h hh
  rw [main hd hp hl ht,amount,Nat.cast_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hh i))

lemma weyl {b : Field 3} (ha : Assembly v d Γ U P₀ T₀ b)
    (ht : ∀ i, (T₀ i).toroidal = true) (hg : BandRank.Models v T₀ S F)
    (hy : FlatChoice.Chosen d U Y) : Weyl v d Γ Y := by
  let B : Folds.Base 3 := ⟨d,ha.geometry⟩
  let β : Cluster.Weight B := ⟨b,ha.weight.1,ha.weight.2.1⟩
  obtain ⟨A,hA,h₁⟩ := CutFlow.bound (β := β) ha hg hy
  obtain ⟨C,hC,h₂⟩ := sum ha.calibrated ha.geometry ha.pieces
    (fun i => (ha.sector i).toLayout) ht hg.waves
  refine ⟨A+C,by positivity,?_⟩
  filter_upwards [h₁,h₂,eventually_mem_nhdsWithin,Azimuth.small.eventually
    (ge_mem_nhds zero_lt_one)] with h hi hj hp hs
  obtain ⟨n,hn,hl⟩ := hi
  refine ⟨n,hn,?_⟩
  rw [show (3-1:ℕ) = 2 by decide,Nat.cast_ofNat,show (1:ℝ)-2 = -1 by norm_num,
    Real.rpow_neg_one,← div_eq_mul_inv,add_div]
  have hu := le_div_self hA.le (show 0 < h from hp) hs
  exact (abs_sub_le _ _ _).trans (add_le_add (hl.trans hu) hj)

lemma index (hd : Geometry d) (hf : TorusFamily f) (hr : ρ ∈ f.I)
    (hm : TorusModel v f ρ M) (he : d.surface = torus f ρ g)
    (hg : Realizes f ρ g d.q (Lap d.p)) (hD : Label d Γ) (hn : Γ.Nonempty)
    (hw : Weyl v d Γ Y) : TorusIndex v d ρ Y := by
  have hs := ((revolve hf hr hm).image_eq g).trans he.symm
  have hl := toroidal hd hs.subset hf hr hm hg
  have hc : IsConnected d.surface := hs ▸ connected hl
  have hΓ : Γ = d.surface := by
    obtain ⟨x,hx⟩ := hn
    exact Subset.antisymm hD.1
      ((hc.isPreconnected.subset_connectedComponentIn (hD.1 hx) Subset.rfl).trans (hD.2 _ hx))
  have hp := TubeWeight.torus_one hd (TubeWeight.all_label _) hf hr hm he hg
  have h₀ (h : ℝ) : leading v d Γ h = π*v.a/(ρ*h^2) := by
    rw [hΓ,main (T₀ := fun _ => M) hd hp (fun _ => hl) (fun _ => hm.2.1)]
    simp [hm.2.2.1]
  obtain ⟨C,hC,hL⟩ := hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hL] with h hh
  obtain ⟨n,ha,hb⟩ := hh
  rw [h₀,show (3-1:ℕ) = 2 by decide,Nat.cast_ofNat,show (1:ℝ)-2 = -1 by norm_num,
    Real.rpow_neg_one,← div_eq_mul_inv] at hb
  exact ⟨_,ha,hb⟩

end Corner.SpinIndex
