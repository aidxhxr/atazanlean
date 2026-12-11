import AtaZan.Charter
/-! Two terms for the President in two steps: strike article 43(5), then change article 43(1). Last, the same change in one step. -/
namespace AtaZan

bill StrikeFive "Article 43(5), which makes article 43(1) unchangeable, is struck out" where
  in a43 strike "5. Положения пункта 1 настоящей статьи неизменны.\n"
  in a43 kk strike "5. Осы баптың 1-тармағының ережелері өзгермейді.\n"

#lint StrikeFive
#test StrikeFive

bill TwoTerms "The President may be elected twice" on StrikeFive where
  in a43 replace "более одного раза" with "более двух раз"
  in a43 kk replace "бір реттен артық" with "екі реттен артық"

#lint TwoTerms
#test TwoTerms

bill TwoTermsAtOnce "The President may be elected twice, with article 43(5) left in place" where
  in a43 replace "более одного раза" with "более двух раз"
  in a43 kk replace "бір реттен артық" with "екі реттен артық"

#lint TwoTermsAtOnce
#test TwoTermsAtOnce

end AtaZan
