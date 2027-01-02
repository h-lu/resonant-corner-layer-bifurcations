module
public import Resonant.PlaneIndex.Area
public import Resonant.CutFlow.Bound

@[expose] public noncomputable section
namespace Corner.PlaneIndex
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff Real RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open GridArea (lineMain)
open ModeRank (amount grid)
variable {v : Normal} {M : Cylinder} {r : ℕ} {d : Data 2} {D : Set (E 2)}
  {h : ℝ} {U Y : Family 2} {X : Fin r → Set (E 2)} {T : Fin r → Cylinder}
  {S : Fin r → Levels} {F : Fin r → Traveling}

lemma integrable (hd : Geometry d) (hD : Label d D) (hm : PlaneModel v d D M) :
    IntegrableOn (fun y => d.κ y ^ (1/3:ℝ)) D (Corner.area 2) := by
  by_contra he
  have hi := area hd hD hm
  rw [integral_undef he] at hi
  exact (div_pos hm.1.2.1 hm.1.1).ne hi

lemma main (hd : Geometry d) (hX : ∀ i, Label d (X i)) (hm : ∀ i, PlaneModel v d (X i) (T i))
    (hp : Pairwise fun i j => Disjoint (X i) (X j)) (ht : D = ⋃ i, X i) (h : ℝ) :
    leading v d D h = ∑ i, lineMain v (T i) h := by
  have he := integral_iUnion_fintype
    (fun i => (Locality.label_compact hd (hX i)).measurableSet) hp
    (fun i => integrable hd (hX i) (hm i))
  rw [leading,ht]
  simp only [show (2-1:ℕ) = 1 by decide,unit,Nat.cast_one,pow_one,he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [area hd (hX i) (hm i), ← Real.sqrt_eq_rpow,lineMain,period]
  by_cases hh : h = 0
  · simp [hh]
  have hρ := (hm i).1.1
  field_simp [Real.pi_ne_zero]

lemma sum (hv : Calibrated v) (hd : Geometry d) (hX : ∀ i, Label d (X i))
    (hm : ∀ i, PlaneModel v d (X i) (T i))
    (hp : Pairwise fun i j => Disjoint (X i) (X j)) (ht : D = ⋃ i, X i)
    (hw : ∀ i, Waves v (T i) (S i) (F i)) :
    ∃ C ≥ 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      |(amount T S h (Iio 0):ℝ) - leading v d D h| ≤ C := by
  choose C hc he using fun i => GridArea.linear hv (hm i).1 (hm i).2.1 (hw i)
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => (hc i).le), ?_⟩
  filter_upwards [eventually_all.mpr he] with h hh
  rw [main hd hX hm hp ht,amount,Nat.cast_sum,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hh i))

lemma weyl (hv : Calibrated v) (hd : Geometry d) (hD : Label d D) (hr : Reference v d D U)
    (hY : FlatChoice.Chosen d U Y) : Weyl v d D Y := by
  obtain ⟨r,X,hX,hp,ht⟩ := SmallRoot.pieces hd hD
  choose T hm using fun i => Curve.model hv hd (hX i).1 (hX i).2
  have he (i) : Set.range (T i).γ = X i := (hm i).2.2.2.1
  have hs (i) : Set.range (Function.uncurry (fun x (_ : ℝ) => (T i).γ x)) = X i := by
    rw [← he i]
    ext z
    exact ⟨fun ⟨p,h⟩ => ⟨p.1,h⟩,fun ⟨x,h⟩ => ⟨(x,0),h⟩⟩
  have hP : Pieces d D (fun i x _ => (T i).γ x) := by
    simpa only [Pieces,hs] using And.intro hX (And.intro hp ht)
  have hT (i) : PlaneModel v d (Set.range (T i).γ) (T i) := by rw [he i]; exact hm i
  obtain ⟨b,hb⟩ := TubeWeight.curve hd hD hP hT
  have ha := TubeChart.plane_assembly hv hd hD hr hP hT hb
  choose L ψ hw hsep _ using fun i => SmallRoot.curve hv hd (hX i).1 (hm i)
  have hg : BandRank.Models v T L ψ := ⟨hv,fun i => (hm i).1,hw,hsep⟩
  let B : Folds.Base 2 := ⟨d,hd⟩
  let β : Cluster.Weight B := ⟨b,hb.1,hb.2.1⟩
  obtain ⟨A,hA,h₁⟩ := CutFlow.bound (β := β) ha hg hY
  obtain ⟨C,hC,h₂⟩ := sum hv hd (fun i => (hX i).1) hm hp ht hw
  refine ⟨A+C,by positivity,?_⟩
  filter_upwards [h₁,h₂] with h hi hj
  obtain ⟨n,hn,hl⟩ := hi
  refine ⟨n,hn,?_⟩
  rw [show (2-1:ℕ) = 1 by decide,Nat.cast_one,sub_self,Real.rpow_zero,mul_one]
  exact (abs_sub_le _ _ _).trans (add_le_add hl hj)

theorem results (hv : Calibrated v) (hd : Geometry d) : PlaneResults v d :=
  FlatChoice.plane_results hv hd fun _ hD _ _ hr _ hY => weyl hv hd hD hr hY

end Corner.PlaneIndex
