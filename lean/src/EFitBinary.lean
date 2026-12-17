import EFitKnots0
import EFitKnots1
import EFitKnots2
import EFitKnots3
import EFitKnots4
import EFitKnots5

/-! Rational witnesses for two-width Gaussian trial envelopes. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real Set Stop
set_option maxHeartbeats 11000000
set_option maxRecDepth 19000

theorem binary_tests : BinaryTests := by
  constructor
  · apply from_hit (δ:=17/38) (by norm_num) (by norm_num) (by norm_num)
    intro h s hh hs ht
    rw [show (7.43:ℝ)=743/100 by norm_num] at hh
    rw [show (4.25:ℝ)=17/4 by norm_num] at hs
    rcases _root_.le_total h (137/20) with hv|hv
    · have hh : h ∈ Icc 6 ((137/20):ℝ) := ⟨hh.1,hv⟩
      rcases _root_.le_total s (17/8) with hv|hv
      · have hs : s ∈ Icc 0 (17/8) := ⟨hs.1,hv⟩
        rcases _root_.le_total s (17/16) with hv|hv
        · have hs : s ∈ Icc 0 (17/16) := ⟨hs.1,hv⟩
          rcases _root_.le_total h (257/40) with hv|hv
          · have hh : h ∈ Icc 6 (257/40) := ⟨hh.1,hv⟩
            rcases _root_.le_total s (17/32) with hv|hv
            · have hs : s ∈ Icc 0 (17/32) := ⟨hs.1,hv⟩
              exact rect1 hh hs ht
            · have hs : s ∈ Icc (17/32) (17/16) := ⟨hv,hs.2⟩
              rcases _root_.le_total s (51/64) with hv|hv
              · have hs : s ∈ Icc (17/32) (51/64) := ⟨hs.1,hv⟩
                rcases _root_.le_total h (497/80) with hv|hv
                · have hh : h ∈ Icc 6 (497/80) := ⟨hh.1,hv⟩
                  exact rect2 hh hs ht
                · have hh : h ∈ Icc (497/80) (257/40) := ⟨hv,hh.2⟩
                  exact rect3 hh hs ht
              · have hs : s ∈ Icc (51/64) (17/16) := ⟨hv,hs.2⟩
                rcases _root_.le_total h (497/80) with hv|hv
                · have hh : h ∈ Icc 6 (497/80) := ⟨hh.1,hv⟩
                  rcases _root_.le_total s (119/128) with hv|hv
                  · have hs : s ∈ Icc (51/64) (119/128) := ⟨hs.1,hv⟩
                    exact rect4 hh hs ht
                  · have hs : s ∈ Icc (119/128) (17/16) := ⟨hv,hs.2⟩
                    exact rect5 hh hs ht
                · have hh : h ∈ Icc (497/80) (257/40) := ⟨hv,hh.2⟩
                  exact rect6 hh hs ht
          · have hh : h ∈ Icc (257/40) (137/20) := ⟨hv,hh.2⟩
            rcases _root_.le_total s (17/32) with hv|hv
            · have hs : s ∈ Icc 0 (17/32) := ⟨hs.1,hv⟩
              exact rect7 hh hs ht
            · have hs : s ∈ Icc (17/32) (17/16) := ⟨hv,hs.2⟩
              rcases _root_.le_total s (51/64) with hv|hv
              · have hs : s ∈ Icc (17/32) (51/64) := ⟨hs.1,hv⟩
                rcases _root_.le_total h (531/80) with hv|hv
                · have hh : h ∈ Icc (257/40) (531/80) := ⟨hh.1,hv⟩
                  exact rect8 hh hs ht
                · have hh : h ∈ Icc (531/80) (137/20) := ⟨hv,hh.2⟩
                  exact rect9 hh hs ht
              · have hs : s ∈ Icc (51/64) (17/16) := ⟨hv,hs.2⟩
                exact rect10 hh hs ht
        · have hs : s ∈ Icc (17/16) (17/8) := ⟨hv,hs.2⟩
          rcases _root_.le_total h (257/40) with hv|hv
          · have hh : h ∈ Icc 6 (257/40) := ⟨hh.1,hv⟩
            exact rect11 hh hs ht
          · have hh : h ∈ Icc (257/40) (137/20) := ⟨hv,hh.2⟩
            exact rect12 hh hs ht
      · have hs : s ∈ Icc (17/8) (17/4) := ⟨hv,hs.2⟩
        rcases _root_.le_total s (51/16) with hv|hv
        · have hs : s ∈ Icc (17/8) (51/16) := ⟨hs.1,hv⟩
          exact rect13 hh hs ht
        · have hs : s ∈ Icc (51/16) (17/4) := ⟨hv,hs.2⟩
          rcases _root_.le_total h (257/40) with hv|hv
          · have hh : h ∈ Icc 6 (257/40) := ⟨hh.1,hv⟩
            exfalso;linarith only [hh.2,hs.1,ht.1]
          · have hh : h ∈ Icc (257/40) (137/20) := ⟨hv,hh.2⟩
            exact rect14 hh hs ht
    · have hh : h ∈ Icc (137/20) ((743/100):ℝ) := ⟨hv,hh.2⟩
      rcases _root_.le_total s (17/8) with hv|hv
      · have hs : s ∈ Icc 0 (17/8) := ⟨hs.1,hv⟩
        rcases _root_.le_total s (17/16) with hv|hv
        · have hs : s ∈ Icc 0 (17/16) := ⟨hs.1,hv⟩
          rcases _root_.le_total s (17/32) with hv|hv
          · have hs : s ∈ Icc 0 (17/32) := ⟨hs.1,hv⟩
            exact rect15 hh hs ht
          · have hs : s ∈ Icc (17/32) (17/16) := ⟨hv,hs.2⟩
            rcases _root_.le_total h (357/50) with hv|hv
            · have hh : h ∈ Icc (137/20) (357/50) := ⟨hh.1,hv⟩
              rcases _root_.le_total s (51/64) with hv|hv
              · have hs : s ∈ Icc (17/32) (51/64) := ⟨hs.1,hv⟩
                rcases _root_.le_total h (1399/200) with hv|hv
                · have hh : h ∈ Icc (137/20) (1399/200) := ⟨hh.1,hv⟩
                  exact rect16 hh hs ht
                · have hh : h ∈ Icc (1399/200) (357/50) := ⟨hv,hh.2⟩
                  exact rect17 hh hs ht
              · have hs : s ∈ Icc (51/64) (17/16) := ⟨hv,hs.2⟩
                exact rect18 hh hs ht
            · have hh : h ∈ Icc (357/50) (743/100) := ⟨hv,hh.2⟩
              rcases _root_.le_total s (51/64) with hv|hv
              · have hs : s ∈ Icc (17/32) (51/64) := ⟨hs.1,hv⟩
                exact rect19 hh hs ht
              · have hs : s ∈ Icc (51/64) (17/16) := ⟨hv,hs.2⟩
                exact rect20 hh hs ht
        · have hs : s ∈ Icc (17/16) (17/8) := ⟨hv,hs.2⟩
          exact rect21 hh hs ht
      · have hs : s ∈ Icc (17/8) (17/4) := ⟨hv,hs.2⟩
        exact rect22 hh hs ht
  apply from_hit (δ:=0) (by norm_num) (by norm_num) (by norm_num)
  intro h s hh hs ht
  rw [show (7.241:ℝ)=7241/1000 by norm_num,show (8.024:ℝ)=1003/125 by norm_num] at hh
  rw [show (4.25:ℝ)=17/4 by norm_num] at hs
  rcases _root_.le_total s (17/8) with hv|hv
  · have hs : s ∈ Icc 0 (17/8) := ⟨hs.1,hv⟩
    rcases _root_.le_total s (17/16) with hv|hv
    · have hs : s ∈ Icc 0 (17/16) := ⟨hs.1,hv⟩
      rcases _root_.le_total s (17/32) with hv|hv
      · have hs : s ∈ Icc 0 (17/32) := ⟨hs.1,hv⟩
        exact rect23 hh hs ht
      · have hs : s ∈ Icc (17/32) (17/16) := ⟨hv,hs.2⟩
        rcases _root_.le_total h (3053/400) with hv|hv
        · have hh : h ∈ Icc (7241/1000) (3053/400) := ⟨hh.1,hv⟩
          exact rect24 hh hs ht
        · have hh : h ∈ Icc (3053/400) (1003/125) := ⟨hv,hh.2⟩
          exact rect25 hh hs ht
    · have hs : s ∈ Icc (17/16) (17/8) := ⟨hv,hs.2⟩
      exact rect26 hh hs ht
  · have hs : s ∈ Icc (17/8) (17/4) := ⟨hv,hs.2⟩
    exact rect27 hh hs ht

#print axioms binary_tests
end AppendixE.Fit.GT
